import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 88520417976457) (leaf 114908697043081))) (.fork (leaf 114909770817677) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 84022336846697872777953286))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 56628003282983)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727649128457) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926672416781)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460010125) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61026184060943) (.fork (leaf 25841409253391) (leaf 61026049777679)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406334308370) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508519) (.fork (leaf 65424767508503) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 17248559289))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030286625992909299906)) (.fork (leaf 136616439954784637960077444) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 57729259986953) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))) (.fork (leaf 59928551710733) (.fork (leaf 44535388872717) (leaf 51132458639373))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 44535523106831))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 61028197556239)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 64327135158293) (.fork (leaf 64327403610181) (leaf 48933972254741))) (.fork (leaf 64327403610133) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653084887) (.fork (leaf 135804250415255) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051153) (.fork (leaf 70925010329693) (leaf 70925010280529)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528306077753) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 17114816747) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4227337)))) (.fork (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4309297) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4358465) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4342103))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4505999) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4522429) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4522431) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))))) (.fork (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 98966247473176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 12080341044) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 12214558774))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 37984780302)) (.fork (leaf 38521847846) (.fork (leaf 39058980934) (leaf 39193231434)))) (.fork (.fork (leaf 39461732434) (.fork (leaf 39864483934) (leaf 5128759))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599))))) (.fork (.fork (.fork (leaf 44834103871) (.fork (leaf 5554845) (leaf 5636775))) (.fork (leaf 5718705) (.fork (leaf 47653020231) (leaf 48458424905)))) (.fork (.fork (leaf 5997267) (.fork (leaf 49935000141) (leaf 6177513))) (.fork (leaf 6259443) (.fork (leaf 6267475) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x59582d9c0a908fff28fa219f019f40cfb033f01530153c0551055302a9c96b44d16276993494a4548ecb03c883c980f2c0f2e079903ccc1e6c8f3a079d83cf92dac147a46d7a1b611a0e0d0a034901b040d8c0d3a028102c7c9d2ac41b052b830a88796d22c45b9878943ca41df9a3f727d61ffe51f6291332b543f4c2c7ca436cea126a88fbc495ba4ea2256c1345c1f6e44149dab0fff07ed81fb80ef00ef207cb03eb81f5e07e407e503f796ad2147a564f110c51b5e86d84683834280d8206c6069d1480080e8078645b9878947df43ffc0b700b7607df21e1948e8bd3a45d30f65c7b3089661ffe44510fd5090e432d23ffca2448491052d0296c0a5c0a5f03a883a981dae0eda078f01e400f8207c207c583e381f1e07ca47cb81f300914091a065d145110a908502058f9458513560b8628e8a15426f6546c00a90cb8b42b1012b0095c055203c03466d14ac087a1995018184590a0a80d16877400d948d9643172316d21100d070685030dc0c4807b2435d01b180d5405804279216202ea415219d4684ae02a901588a336a2c8436521b311a0e0d0f068f01a980d7406c10363036780d8005d445cb052668c1c1001a2f8518102ea346351a0e0d1706b701ae815e48aeb42c3010907a9c21ae1afc06ca0a4c945c51a140d1f06a7035d80d840d9f059da18e28bc41b191a0e0d7e0365052668b5c2e5815ac05d449150aeb820023ffc92f4059e4467a20b8105ecd6a0bb08d6f06d502bad195c8ad766190d8e46c7a61351a140686068f81b081b56059e6864492c82a421e8914940b8602a42305c95e64b8b42b1017510aa448c765bd8d5a8a28c8d0703650c44d1ae48d73468781a240dac0d4a06572136918dc87960d440d6e9ea105486692a1f39095c0552034101e010a5805022891a2c7c172c0ad605c3015880ba886c646c72363d1a0e0d0a034301a380d520d7b03650346c1a9c0d76036101ae06a4eb9f715d74a130f89090e42a4219691ffe506d45bd02dec0b7c0b7e05bf81d601d660ee603ba03ca80f2c07c603e883e980fc40fc603f223f2c0fcc09162875a1478163e05d44363236391b1e8d07068501a181a0c06ca034f01b081a4e0d4706d5943cc1f9ecadd4296012b8783c1521a19007b84294814a01e0e8f4b42575075a85f94301163e054842ea21b191b1c8d8f4683834280d0c0d7b06c3835d80d840d1a035c036aca1900fcf656ea1a08095c055002a903c1d0a04424107a5a30a8661207dc5a932f5389bd621ae0a9085d84523818e019568b3b465722f6e75bd42c83dc4217ca1704add465382c7c74ea89ab9ce705484257015400aa40f07443d507882a433541095804ae054b815400aa40f0742811424c1f9e8682283c226ac18543309058f01f710ac405d44363236391b1e8d07068501a181b0e0d1f036101ae0a0ecd49a0bb0d078458f017510d8c8d8e46c7a341c1a14068606ab835781b0e06ca0361036ac140e497a02f12cfac30d80f7b43ee33a7411ec0907445fc52687a5a2c7e120d24b02cf417612aa844184f7510f59120c8bfa0cdf98b482a423ffca09e851e02a8141980fd337b2a0c88fd69bd90548682a141549b208616075b01d701dd60eee03e403eac0fd88a4a07a72140675243cca6c84329c9a2c4ed3057382c7e769424390a9085d8432d23ffc9e0c84ac04ad0256c095c054e02a9140a118bc0630031883af81de60ef6079d03e681f9c0fd707eda3c39092485020695a1a591a0e0d0a036a01b1032200fdf4341014b041d04a131f7f090e67a793d48a040896603a503b2c1e4d4066121c8fff280a03aec0ef0079a07d7012491a568d07036302c7e7ad424399ffa4fdf43a483b280ecc0f1f079581e600f38079e477da12490d0405020296034ad1a0e06c627ff22e18163c4e8682e43c9e080085d842ae02ae81576055e055f01d501d56076e076f83e180fa40faa07d90203817760fb643c121a080a58050227f1a1638274e41721f3f0b1f270f13a950c0c4eb20800890e67c2889949f7088b6045b8117011760e8e03b603b781dce077a0763a1df10a580502034113ef9477a872c472da39791b7c06e206e5037ac0df406e4058f8900884a41dc687968b7305c3015880ee2c34f0b3d0b1f0487214089f66887f9ebd090e67d823aca7af41001121ccf5f422001104110c074603a903aa81d7e0e8f43b12cca80a5820a827c828ef50e588e5b472f236f80dc40dca06f581be80dc82402075722e5815ac0b8611b685d4a1e5a18b918b68b73061b818900ac40582475721ae920d8d83a0b1c05020200224399ed888b6045b822ec0ed80ee703bb01de81d8e877c4341014b0170c056202cf21b091a140d8e02ea22e5894261dc69ebe8752075903adc9eb24f5f475f83a3d0ec48682029610a1d0b45284e121c84924695a341c0d8c42309ea9090e43a303be995a493a509250b8609d0cac7875b03bae190c7c0026d417610cb4cf484617018601d6c0eeb9b314f15058f81001121c85d8679693c9112ce096b03a48201c09248d2b46972341c0d0c0d1e06ad01b040d8c0d7f05c3117140ba88a0f05cb0233e4efc10010bb08aba055d81d500808080e1140a4c28695c1001121cc508422002218170c056202c0a1ae91aec8d07068501b281b5e0daa8e2f0400448721024081408b7022e022ec100c080b058f91f0d0ac40b96056b0cc74984c10019e028409020503bae6a8424391ffe4eb02778a3af81e740fdb656c264410da88dab468381a181a560d8f058fcd9b820033ba5102c0749079793459194e0b1f9b890fff276692d689da64ee207d701fa66a853b7d1e4c0f329aa14ad522288fbc49a2e4d5c275103edc77ba49fa274f8f56a4fd139007ab41d2a20053b3d1e4c0f3297054ad5268bcb8287ff8329c9d8e8eb60799137003f4c10019d868408058fce758200217611ffe4e9e455d02aec1f540fae458f13a959d4c8c17280105d843632363d1a0e06860365036ad9f142ec91ffe05ea062f03afc0f380fb207eb01fb99d3d109a163f3a66266e2bae163f38e20b1d2e2e7de23bea176485ea884d0b1e9d090b1f9b4f0deb65c8a36f80e588afe9cee4e9444b303c9a5c5cef743c553a3d0ab80ede03c903e9a6d3d39109d168766076fcb8ba741a1db01e3e0f8603e3139e89c803d1a135738e29cf84e7e673fa26ae73cd11887a3d2e2d1d9537121e5407d197174db86ee9076e03e8ce388200210200800880f97170fff2722139789cd68eda03e521f300a03396e9cce8766076f83bba71cc21e89cb2247e1a91139551fac0ebf03ce01f9a49f43c7c1f0c07c89c73087a272aa2db80b64172907854d5ba729a21ee7244100148fc4e4e440783ada5c5c21ec1ffe249b2720938e06a461e1a0ea20f1e03e083e3a5a443a581d56075c9c7335231e170548671c23c7c1f0c07c826ae219f80b692e2e0a90ce30479581f481f8e0fce24fda19fa4e1c10010bb0cdf9455d02aec0abc0abe03ea01f6008080bb605dd9345d9c2688fe02a4219f816d7387610be513a121c9a25508bade8173c0863806c721260119e8d0a1a3f05485e8301e0972ba867e05258553d0d8c8d8e4364a341c1a1406890695836bc1aec0d9f035b015211ffe2117497c2e78118d6061e525930aaa6f522d7c9bea85b495ab05b41f78937b49bde94bf452b4442a6d6a16da6cec16d8aed4147a6c8521d0200415210bb0865a4573937810bc20cbb256c2329c0cfd2d0a0800854866e01371919f6067e02a602a780aa20aa60a3d334582dac0daf59948341c1a6406c6120c82e180ac40baa5b7902bad67ca856c72cd4db9465392e2d080085d844b5cd2482a4217610cb48c2e030c12b550cfd36629a2d2d361a0c8d0b43442341c0d0c0689036301b501b640d9a11644d9fa68b0fbc41fbe17e903c42f3e995f4cd60893c17a6516401b19195c86564683cd9ea1e90cae863749e082d892b5c3f0c2eb9175e85c4297b4d91611e234ad1a0e06ba058f02e18f91c2dacd17c15211ffe4d5d452581480148c0524268b134949b088796256e87e4a6bf81df01fbe076207db49f887ff935e41fb60ebb03bc03eba4fc4100517648cb65f78a12d812dc096f03c883cb81e660f3b03c723c690f1485010615026e91c0c8e0746df01b801c3c0e7f038713578199c8a8a47e1053a44cd0b679aab3ef11f3d172b0b9685e04678e078007874ad482003353d0812040a9aa13ef10ef90b1e9717090e42a4219691ffe4d2645bd02dec0b7c0b7e03ac03acc0ee80f2a03cb01f180fa20fa607e301f910fcc4add4783a2ead194e0a4a0523814840d8c8d8e47a5a341c1a14050106c381b089a5405909671043e0615925e495be1f72163d34861fff2d76313a24a219efccfaa672134719a248f1e03e0cb8b87ff9345897168f2607d72fbc47db43ffc12cc079a5f78879e82a42329c148e0521020021761344a856203632363d1a0e068606830355c1a4e06b806d58281899f44b8b455d82af815d68caa422f040042ec23ffc102c096604b3812d012d40749074b01d981e3e0792079581e600f34879c040381018176e05de261a4ce182ec217800bc32e2e0a908b861cb182ebd0d8c8d8e46c7a1b210d928d07068501a181a1e06890695835781afc0da606d7836ec1a3e0d4e0359035d80d840d9f068d035580d6c1499265e2292c14940562108ba32a810d62bca0cb485022645932300cc2ccb244872de81422e89326657090e42a423ffc993e05621bd02845d15e48576431c01950119e84980583ae7810c3c8b0e04e522a5925c415210cb4cc9902aa219d02434195a10d6890e42a423ffc09f804d6030f032b90ac437a0431c02c1d093124b218d6845e121c8548432d223f898fc8cb70635832ad41c00c964249229f808e428aa0cb486614487215211ffe4c4b05738c66510d4383542b10de81422e84640231023fc0f18849259f2814a00a84305405150895d1e2e8f1b444d82a1c133c4c5802aa3313113f486540575a2c3c0b0289c725f10a67029c213883192a49806df0405c1c0c0e2b24c0a2add3b828afe9892195a10be0ae763330b9a060b824390a908fff0573815886f40b3f94231023fc0924854202aa219d944aeb05402c4827e90b0289c7345d0548432d232d90b44183264ad8f3ed0d8c8d8e4364a1a181a0e0d0a034481ab81abe0d8606c501a381a560d7b0699835d81b3e0db7035b02cac170c4bae028112ec90c0c4bb8078db2ef80f18852625e183bed9788885f1c1bb26051c0c870446df01b880dbc0df2073f838b8679c18d905cb12fc80cc2cbeb433901910152c0cce4cd3214e80c4c0ab745438f17865b2333c18d6231a066723c5915148e9e121c8548432d219850c880cab65ea21524334ccbdd02492849111cc05980903090e47ff8f54c0934061e19f4a2c1d161c0b2e0b4d090e42a4219690aa89cd6067501504092484501ed0216311634846202d20167915f612723c82243a9782887a97814bbf060b87898573c9ad82a4219690c700cab4507a1912217415210cb48c8e0655a28ad18d6f4160cb48cae432b231ad991c15210a3c0a4b05250291c0a420efb43c4a1e311e368501043d12e81185726320ba249ad515fa1cb11cb68e5e46df01b881b940deb039301be80dc80b7708e3341086f5a37bd1b7c0dc703960382a495c1001121c8ae725c121100110c091f024803af9cf052d8196d84b6d65b9a3b5c1f2e4af3344b0d0643442341c0d120d6e036a03668966a195a0bb0865a656d10ff11dcc4af33e434b6496d3079003cb03cea1ff43ffc1fb6077803e501f9220152b7495b03ef103e7441087ff92d2096ac879003e52fbc43e7410051ffe081f221d875ea5a923b2c0f2c0f3a96930fff25a683f6c0ef007e496934add1f7892b600ef84aee958f040044872329c968488b7045da197a59ea1e400f2c0f3a24e849e687ff92ce01fb607ca03f249e5a5932168895d72cc20bb08c8b05a501789158c2bae172c0ad605d721b191b1e8d07034301b280d7022c893754adc259123e3c1f8d278a6a444b1e43e601f9a4ee424390cb4cb0e24f322dec16fc09161c52a7c85492488fe06c7234281a3e06c202b14af684872124414b40f8b024512c100f00b1995db2a864c683423f8170c1a2542b101b191b1c8d070685035f80d940d1f036105264309a859e459da18e249641b191a0e0d0603650d5a8c26c60204944183c779105d8432d218c00c620fbf458f016c8172c0bae43632341c1b0e83a230d8497a336f3ef11f9f05d8432d2317c0c62845e7de23f7e10f40a5692353ef10fd90548433f49e68487a15211ffe092a077921dc90d043ef1607d212b80a581d92121e8fff255da24a812560eef077923be90ee4876843410295e07d43ffc93fa4aaa43c883cb81e660f36479d81e511e7cb46e03c521df9185405011a5682dce1e5c3ffc952c07ee03af03e581f5e0fca03f503f791f7c87a843c32d2b416e64a9a2002c91a855b08a510e82a43f8b1b4a0f25320fbc4884c443b07ed03edc0fc28f9e07ab21e21163c0a560200224390bb0865a47ff8576892348b5f0aa7af4507a1c38ff0c04092880d8c8d8e4a4c8cca4913285621bd022e181a0e0d0a0695835ec1b5e0d761f40a20a89372881759a50183115d405f8042339a98487a1521196c84ac04ad84c9d6a440d2b46972341c0d0c0d1e035d01b040d8c0d7f0a4c9290d0a600531075383e1c0f920f9b07cf21e051f148f465a5681a0818540b73043d3719a51e21f580fb40fb743e82d2b40d05284e946887de4785a3d3d1fb48a56043d02dce47ec10010cb4ca2703f801f851d8c0f5643c425768163c0a56248d22d7e5084d2b40d044a2203d51284c7a542ec9196c8c2a250b2319818ce076103f023c3d0cb08b73043d1704a1e5a2d7c163d284a165705ca0800865a45c3414983f423ee90f0887a6452b8fbc51854068205b9812b0264e8d2b4697221e81a0e06860360835fe16341521095d27e27de21fa27de205011ead0b6a058f02b9def84100517648fff025b025b80f220f33079b23cec17940794479f2d1b80f148a57872505b493b90fff24ef127643c35277893b23c2e18d68c5a29322cfa0b2049db927d059093b1054842573def847f49c682a4324f9170c49d342a849118c0409288459126e60b20495b02b10e58c93901808116402b58575c15210aa125720a90c96d42a80164016d6493e4c0409288459049b94c1e02b580ac42bae080085620d12ae58c15d686c642120341c102e8d7e041505265bd041005121e85d10c34924ad2bd80e064703a1c111c148dbe037001b881b8e06de06f90385c1cfe070e071701ca0679c11c61a0822ddd08d80907423c023cc125c88264539813099edc61a4925695ec070321c111b7c06e206f9039bc238c059231010401426f226f992f684d1026110029a7f8bb28637440f85b905d0091fe1934426f31ac5238c86fa437101b843c841e271ed7494024b5216c8a8fc16408d54854844ad84c9d1a568d2e468381a180d8c06d406cb88b208b8a32ba92a815221b5e86da468381a240d8c06980993983284ad81538264e8d2b46972341c0d0c06c6036a036d81b2e0b8624a32cc782ea417610cb48cab465722fc80c88d4c60b4405b4927b05909251054842c8124a18d54895b0993a34ad1a5c8d070343034781afe0d970a4c88b2045ba47c35cfc040085d924ead69fa26fa9248132719a9a6021164417611a568d2e468381a181adc0d0b06cb86080459092d62e8017040b8e123fc096424171a1f116f88b1b23ae0a9085d844ad84c9d1a568d2e468381a180d8206c6036a035fc1b2e45c50a4c832b91956b34a3b790e5b4a07bef382a423f697de2868202a801548264e8d2b46972341c0d0c06c106bf8526416ce41036118030a87a7c24390a90865a47ff922a909220a5b052f01d441dae0f1e03e083e380f948f9702810405c81fe07ce42c8019f816d605622467a2928148e0521235887a2a46381e89457e46a904df21ed909700638490d05d8460b922e91a0e0d6e036a02bc915d68cae5ab5210d0305e0c6e4809054842ec234181afc06ca1ab50526440323c7545792689518dc21e502a90178915ae794a0a9085d8432d23ffc912c8c5f0318819781d7c0ef307eda1408202e40ff07efa19f816d62049508bb1dac360c1001121c8548432d23ffc90e68b7b02df02dfc0eb00ee6079501f440fc407e448190140881fe0fcf433f02dac0b2005d44363236391a0e0d0a0683035ec0d940d760c26af538102e88467a2d054842ec219691ffe485c4617018601d6c0eeb03f4a1408202e40ff03f6216400cfc0b6b05c30158825f09720611e25cb835d41001121c8548630821408202e40ff2354219f88f9447e505b59200987dc97460a75837ad0dec8dee46df01b800dc406ec06fd01c000e0c0e170713839281cee0e8a037501bf00e12072403950399c1cde476a23b7111600a08482c23b621028116e045c045d47aa820022439121e85484204011000882044203a623a79182e441042a701548902286d446d52341c1a1406a906a70f4401d36c759074fa41508c341d3a0cac8cae51498321849688e9f620ba341c11ec448244c781a88889c04d844b90e9b820031ff88ed8840a8f9d0400448721521081004400443010081014059005c30158873c0858142a801ae91aecc7e3468383428135606ca0346035bc10d622c815e507490765476c8200224390bb0c7ce239321100110c074c460b81640170c056202c0a35d91aee8d0a0343035bc8830c3d642fe0aeb820022439116e08bb8f87040142c8811698b7844aa02250f3f0485c15210cb4859005c301588432e859e42a801b050d848d07068501b281b4c0daf06b7836381b5422c81991017510cac8aeb467382b5c64b41521892c43ee4ba3053ac1bd686f646f7236f80dc006e2037601c000e0c0e170713839281cee0e8a037501bf00e12072403950399c1cde476a0767a2928182e4410454b815388edc076a63bc03b5911ec4482622701da512e40a0e46ad2356d1a0e0d0a06d501959496832ba452686d446d52341c1a140d5e0365036bc1b6e440e0a2d0bb263ab8cb68595c7268b9713278200a32d9457e24210af6103ac137c84de5218110e9486c2ab744d52235c084009872231c728847b1113a241411b08e908a7221f4b10e918fe0c7e230b0cf6917ac8cce5213a327c19ec047a49fd0bb2465b2d24809c00a0a2395033398e640bd663962180017fe4425239b110e988a08a1a423d24278487a2aa814e6179329390bb242e8831fc143c850e42fb179585d931ca05eb414e818fc143a196c9689199d0548638aa256c264e8d2b46972341c0d0c06c10363035fc29320b6b058f91715024c176189f4196a080085d8638111b5515740abb02af02af80808080e05dd82dac8e0a0f47460b82c7ddef512a1457e058e2795040042ec2259c0968080705db82dac893c46ee03c4b12a1457e46a902c701e3171fe3d0e02b102e180c707c0e121c854847ff82928182e0cae4635818e0163e17a65c7f836392932056205c3084fc1a142197426c2347c1aec0d9f0467a13f009305d3a0a90c6d24525449c82a4217448d568a470290816d08d6207a043d0b132d11ec0deb46df037c81bf40e170391039281cac347c058f8e3fc0b28443a4a4c815101514211750cba17400c6808bf11188b5a915f91aa4137c84de47b5a23da242c2dac0b211316897678aa8cfa077c0200215218d0c417207db01e7816ce467842a602a780aa20aa60553851e92dac441406d7a36c91eac8d070343112a11adc0d7f02c7052646f40856205c30dbc815d6a46515e505485e7b918e51f6c079e233c21544154c0aa788290548620021d890aa0055282750548633a318710aa1186e8c72417207ab22d9c8950a2bf02c7116c409bcb96303d8a1588170c040042ec3193887e8318e19a32e3fc7a1c149902cf222fc10540486440ba37ad2bd8042202b6036f815d686de03800cd2881d622561355054844ad81538264e8d2b46972341c0d0c0d1e035d01b040d8c0db606bf81751293233e542cf2f424119e84462b490bb2465b3125887dc97461e7b837ad0dec8f5646df01b80328222bf1210857b081d606ec03800389c1c940e7703750399c137c84de5218110e9556ea4364873461305b3bbdda073110e92eb28a8b81d50aaa11db231f8bacc15210aa4457d264f054847ff83aec0ef0079a07d7117dd09f4055a1a91227fc0f60c5fe07ef310c50aa013274819c0f082a42292816d640f0611801a18264ed2960a908fff22f4226ac8b1e0fde433f116c9891a852122f501ee9897712f28b6a85b48b45054847ff81ea18baa0fde514a1162c886287ba42a801548264e8d2b46972341c0d0c06a206858365e077415210cfc45b24525016d00a90c5c244ad84c9d1a568d2e468381a180d8c232b458f02e1818d633e50ba945c0625dc4c187ff912683dd437792806d0aa0dbc971446df011e811e40dde06f5c42d87ff9163c89343f7a163f15f23268c0ec4ba5013000dbc8dbf4b8a236f80dc0047a0479037781bb42321444b23b782a423ffc154e055002a904c9d1a568d2e468381a180d440d0b06cb903b80f508fff22c783f7945908b76452840dc65f50e7f4a74921382a423ffc89968deb46df039fc45281df26218b03700aa005520993a1ea116cf08c20a908fff02e8819f816d6451b2292b132d89760deb46f7236f80dc406ec070f038cc1c940e56037801c848a963e52100101ea1658cc4c6454f815280a420f7f447b02c980bb08bb247ff822cd89ce154f444d813710d8c898f0300026781a0e0bd647b521aa417ae52da121e854845d923ffc0aa005520993a34ad1a5c869861180341c0d0c068903d421b501b2e06da196328b200cac8cae4643110101efe88f62293822cd89ce04dc426881800133c05720453a12a82d741744593415882cf415211ffe07ba452391245264e8d2e516ea1a181b2e8b220a908fff22840cd604590451303dd2291e249d132d89760deb437b312a91b7c06e0070f039281cac06e689f3054842ec219690aa013274695a34b90d308d07034301a240da80d97036d08b21988410050a908fff224f0cd604590244d1bba01ea1658cc4db429083dfd11ec44e7026e21344343d136608028bb242e881308130c082645eb215c467848bfe02d721511e87c32b989a0195a08028bb24268877140c00082645eb22b3c0894108668d48c6e063581b191a0e8c5a090c890b42348235808f4d1ae163e189d100108b20170ccd1e1ffe44b442c7112f087a21ea267a8cb1a0dbc971446df011e811e40deb090c848685d923ffc895607a859ea02bdd15ec9934456f9483858f448386f5a84c86f742ec914ac17401f79882a0457e22b54c9a2316d2766137a0da8b3271b570b6b060bc43085b582c7c66b022c8892717460a758d0a9949418e033725e9a16d6063810010627523fc3ffc890807a847bfacf5011ec1934426f25c50f13c164a222416d21f64100517648cb64527023d82822174608e6853ac87dcb42a221d310e41bd686f646df01b801c2e0e1e0b9ba1ba80a080a37521b018100ca0082645eb2333911ae05680338176382002176115740abb03e881f501f6c8c1705b5860c0575c152188a807a045238f5682a4229280a443dde7de23f6a678233c58875090f465b22aa8155c0a8a02a20cebc199c892e45c7241d82590ccaa21f412c80b24332a1a8125c707de6105229e93ef11d8d04b2483104b2120b8f409156e8deb453b829d81b7cceca1657036e6638356a78370a6b0cc304014487a12c8090c845a441d024ed190cfbc43f8432d9199c85460ed5acfdd1c2c8dbe0370037ac1be6fae60a9085510553441486cbc3d8847b014712e68242e0a90854c054f103b59cfc2c7a1fe4159859dc15210bb0865a59ee81918191405e24330a2e2814d6cfb20bb0c3eb0cb543fe1f2923ffc87a63aee0e940ecb7ca5040044872e7880800890e5f29222dc1176de820d948d97468381a180d8c0db246d90b6f0a75beb985c343e08323032299f0c243d196c8a721e8222add14148a8a11db01511ddd42ebd0d8c8d8f468381a180d940dab0f75334786d587ba832b417611b2e330c46573ef10ec533d10cad0b8618ca02ebd3dd40d8f4bb8334782a42329c85840b6721c890e788782874a0747a12b9f78c152187623ef14257015400aa40f0a03a401d901e1c0782077d81e001e0e0f060763c2ae8200a152117648966025b025b81d960790079301e581e640f3a05e501df9872409ba025701e5187341e2a196c8e0643822d3dc705415210a480b96058f0b1a0494433df0aaa337d8595c191847f02cac0a90c2e621848fbc50958095a04ad82a9c0aa0055221bb108408440421b21bf90d5e1bec1f087af01e8a86f487d0619140f29ebc03d291e960590274d090e44d5908e486d488b603a301d981db40edf03ba03bb81ded0cfa0800890e61ab90d3108800441044303aa81d5ca0a8062da1640170c056202c0a189015ac0b9608378b1b82002243908b808bb076f01dc586184103456b02e58663a1b06867e8f1e03e081f081f1c0f9703e230c44683007ac458f82e58170d0c4e864d0cf68460124a121c85d8432d30c8486608631032f03ecc0924c30c0695b040d1a0e1b06080085d8618890c750ab80aba055d81578157c07d1231b090e479503c9d09248b1f274b423c4695a341c0b20e002121c865a6118103c8264eb41805bd816f8163e0f5b42ea248a60784217c44fe430c42ae03eae144482a02fbe934918b7040145d922598096c096e03a503a5c1d960ece03c803c980f2c0f32079d0f9a085f0c1e077bb090f43c5257741374b36f470321c111c148dbe03710371c1be406f006f7822cd08b4890b449d908e8200a2ec90b4440fa20b922598096c096e03a503a5c1d960790079301e581e640f3a1f340243d163e42c52164307800f1489ba43822cdbd28ec86e2049d81bc022d4e3fc7a1c14998207085f0aeeb0780fed4163885260b6702a430a807de284ae02a8015481e14074803b203c380f040efb03c003c1c1e0c0ec707478d29c264e8d2b46972341c0d0c06a206b70342c1b2e4108077f2dd801656da820a90896603a503b2c0f200f2603cb03cc81e74077e42c9012b846c0cac611fc41da02a4308207de28aa702a80154884508b672143c27ba11840f282002243908800441044303ab9172c0ad605c3015880b02906f162d05d8432d309c518be0631032f032f81de6132750850d2b82002176184c88abb02af02af80edc07c103e881f50101c0bbb09d38f9fa12b81dc40f880fbb03ee03c9c264e8d2b46972341c0d0c39630351422a820022439849a845c045d82e5815ac0b8605a72464c2ea424390cb493a5211e10910264e8b7b02df03caa120c3c78172c0b8602ea21b1940b88d070683356a832d232fc0cc04c9e10fe0e8e074b03a981d560eb303ae01d80264e8d2b46972341c0d0c06a206b70342c1b2f04228420421b2110108798442bd7842d887d082d88f4a8200a1042090508651dbc3d781d9f0eaa1bb7874ca10b2f5e1842703ca0f440f4b0993a34ad1a0e06c684190401420901da12bb6daae8412bd7849d107d089d10f4a8200a2ec912cc04b604b701d281d2e0ecb076701e401e4c0796079903ce80f2885b120f081e2913748e064705236f81b8e0df206f781cf8238c0cb246431079d264ec1e4599606969e7da1a181b1415dd0485a11c1fe7cf8510a9085500993b06f91a5c99a16ad5040145d921688165640fa20b922598096c096e04b781d281d2e0ecb03c803c980f2c0f32079d02f28179c0b6720de30658837eb56a5e78a89e0685cd24d0a9085524517090f465b21e2913748e064703a1c111c148dbe037001b881b8e0df20735039fc0e7406f00717039bc0e7c11c60659a32c92e4806424326019b819b40ab74316218a909ec0a8b049725774121eb36f449d88af82a421488147e0f1a5a4e078e82a421df9095c0b6a203aa18500b70418404dd01e2968349554458f3569865b238191c0e87044705236f80dc006e206e3839fc0e740e6f039f032cd2e480642466d01648317410010a90865a5f78a12b012b604ae0553815400aa4413a078501d201e1c0782077d81e001e0e0f06076383a3c264e8d2b46972341c0d0c0d1e0351035b80d7406c103630342c1afe0d970a4c904f482848b5f05c302c784092856202ea2167967ca8c73033433719a5382d9c82100efe5bb036a0861502d9c82103bfa08028b73208f2104010fe0e8e074b03a981d560eb303ae01d80264e8d2b46972341c0d0c06a206b70342c1b2e412246151042474d42d9c82100e9a4aee3689a07fa15701d540ede03c903e981f560fb32079234ad1a5c8d07034301a881adc06c10685835fc1b2e1499208322d9c6ad40b1f40ff07a44aef030a816ce204945c301589b7bcced847b6a3bd472f28f05f79c10050a90841102090fbc5095c076445b9b42583e103e98993c342c6ad488e26ad48d1a2dacd5aa13fd039e13f68e9a125c889605c723128a4f04de8200a243d196c8a76053b824b9199c88a60457af41c8f74ffcc5d943ffc80d8078645b51034909f440d34435352299ffb52287ff902b90a3c0a570527814a80f508f7f43dd211908162c06d44872777d1a0c8d0b46872f6f41a0e0686068781a481a6406c1069701b00090294990239012490b8833fe457f059e964f0d5a43bbf02861ffe4070203981ea1814a86062037aed950b20d5a6163c2c9e1ab49021e04f4152108c80a46120d054847ff82e18811207ba528722a7c0aa2054a054d0553d0d8c8d8e4683834281a560d331a8fa64cd6a3a097f0f61054845233d128200215211ffe0b861edf0e3fc7a1c0fbe4a4c8f714658807ba4232029180902859e44238105840bc2c7def84ed95a91c15210a48086a80db085f80dd0b1f638f0ae777f30b1f60d3052c1f7c812c80a908fff05b3900281f7cc012200a22a5815360a9f1dee81ea11ffe4020202b0242d7ebe3f1a20268f7f86f5a37bd0df08dbe06e3837280e580e0a073f3dc08200215211ffe04864485a22fc08e03f5f1fb0a36f80dbc06f40385039dc1cfe3f680ef9032c92fac97d508e101ee9190c06341ee02381d0dc00de7038482c7c6ad23cfb4343034f80d4206ae06af8fd650a128a2e44fb012e0132e07b04aaac01185d923ffc0c0c0c1e061302f590e588e5b472f236f80dc40dca7fc33fcd43033ff1842fc00d8487a237d093c093b13b50fff1a49821e83d443ffc7ff2885f20028d24c3d442ec92fc286de4370a1b911b7c06e206e501cf00e820e5e1ff9921585d923ffc65f4bef31dee81ea1183c0c2617ad3bdd05d923ffc0f508c1e061302d9c17ac872c472da39797de60dbe0371037281f7c8deb037d01b901216b410023803dfd163e05d85cb18f3ed0d0c0d8a06cb82b587f9e8aeb432420b985cb02b582d4c15211ffe32fa07df216c07f688deb46f7a1be168640dbe06e3837280f74872c073f838281cfc33fc07bfa28f87e36bbdb1ab50f421a1043ffc090c890b445f811c0163e35691e7da1a181a2c0d3e035081ab00d5c0d5f06cb8fe897ebefe7a1ffe3f9d46df0fd847f221ea21ffe06de037a01c180e140e27073b839fc7e0e0f7f5fc70fe3c3d44d5a865f8d5766ad4d06a0800854842ec23ffc13563f68065925f59686811c20bea832180c6807ba451f0fd6513b6053e1f9a8fc1409c20a2e43d82263c132e04cc026f2205d0bc48e074567025ec0dc005094419a1c2414ce088a09d90401439f2af711b8e083e07050fd68413438180e78f7020802872c49e1236f810b4936a10b4137a0802890f465b23ffc1ed4a3a64703a1c110dc006e2039d038b87e7e0826423f2209c2dd48a8b04a78299c0cdc18dc4284a190909c40bd7097d040142110215810b409f3453d81518145c8ca645f7899a8200210050a9085d845d92276c0a7c0a2e44c781330132e04de42f12205d0e088bd70413820ac0dc40bd6441325a451c5c0c9704778299c940cf7003d44fc4d1bd686f846df037281cfe0e7e67f90bb24485afc1d1b7c0e06039e032c92fac864e051982f5917d626ee0dbc0df268210548465925f59190c0634028b228b9140e84cc04cb814d046125a46163e3ef605b3b30885b38d5a46ad4d48a0e5894e923ff040145d921a087c8c855c055f815801d540756076f01dc00f2407c207c383e981f4e0fab03eb03ecc0fb4081a0207017900bcc0b1f02810fac17da68c2a1f0a87a49f64a2d7c6ad2335802c90cca47d948b731de407d09f298f069f6101f410b620ad61e780cd606652ef0e0b443eb805c302d9c0ac433581c7f8cca4738e2bca2e92243e10be23600783214b009640b671e780cca5b884f9400f488c2a052b8f9657d4c8b5f1ab482dcc77921f427cd0087a1f45afa4416ce056205c30f9b128f48daf46d92341c0d0c06ba06bf8ef09293206e21bd0237b8117e121a0b623cfb5251080080d0c06b876a73e8003e8216c479f6a002034301ae01afe36dc0a3d0cced9a9c17610b440b671cb181588170c3e6c5001015d915e4947a45f9836bd1b6498ee468381a1817b406c106bf9f0385b3868950ac40b866dff0cb642ab01560238ca3ef06f9237d919648cb346df037280e6c0e8603172781862dc3c197cac34fc7bb10b5f1ab48f93c76cac6664944356a79ed0b6779f3087b118fad3c51c6c871c46df01b881be418d9208f054845d9232d97b8c8bcf030b030cc0c340c360665819981d6e0eba03bb03bbc0f300f8f07d503f181fae0bc705e5833187c38851e055902abc14ae052c029503d3d1e168f735f0ea163818b48e6e43700cef81ebe84fc46910ae77c273e12430a030a81e9e8b1f1f098899516ce3cf179ed086a6a473dee45af8f8281e168b7303ef2ef290b1c8996686e062c439b239bd1ce48dbe0371037280dbc0df2038201bc8163e3df04a57016e00b24340e03ef23d7d7b6a35691edf0d2d17b7034ae1e9f352352513b659eeb83c2d686e062c439b239bd1ce48dbe0371037280dbc0df2038e01bc87bba885f0a573bf98200a6364163c3dd842c9340491b035239ee58d0dc0c5887364737a36f80dc406de06f9039dc1bdc0e7b682d085f1ee3a140468343d3e411618b215cef39e0dbc86e446df037281cbc911a137cb66c09bd0b867aef1554468321a111a16bdac6ad30548429205550f23419690d248d27468381a181b5e0d8f0a3d0f1705d7c341c1a1406860363034e81a5c0db20a3d02e587b208bab4585bd918487234ac1b5e04924a3d01188175696f709030462090304004423823fc168e0817420b059e9ebd090e8487215212aa88524068321a111a168d07068501a180d2406c60362034b81b64147a05d5a1710092488e60240a16585a74171031de87b60a02ddaa08008548432d22e583c4abd0e12320b1a00d8c8d8e4683834281a960d7b06c381b401b5e0d3306a7035d81b3e0db71eab0f4fc102e884602120211c7a328b1a4aa5af5490c4cd5fa0800bd4c5e92bd498447330b8487215210924854044af0400420a3d1584df8f4cc7a62205e0800890e42a4227d86a08841404470205d092485402f45040042ec219691ffe04147a3d040045d52528511cc04a64240a211922741001108cf4660800890e42a4210501054082b19858124911cc0481454f82a684e541001121c8846044f8205d092484146617082a020b02c1d0b408bde2703040042ec21091e1b4109058b410582c0c366d42ec1b3a16d4250c538d097213950a8a0ba106c143612341c1a140d8e64eb0c7346353c650a9108f720ad05b60f050a7f0cc30a720236050e825905f7c080284864485a235c08f4209a1b64e59e489aed966926a44d6ad53ce846a90548518da8008154c1ed266a7356a46832342d1a0e06860363034b81b641f21465b1411477b0bb2465b22cac79568c5e06330319c0cc80cca075f81d840ef40ef703ce01f301f6407e607eb02d9c7980885f058f8d5a472c6356a1db281ea91e1eb4ad0615084cd0964073c473f236f81b9406de06f901be1e56cd24c0f548c2a052b81961163e073c473f2d48c6ad2396306df037281e1e86de06f901be02fc211c612018ef143f04ef690c0c0c2a11dea1cb11cb68e5e46df01b881b940deb037d01b9079048a5a03a883a981dae0eda078f01f041f160f8e07cb81e8916ce3c880c6c82c7c6a4607804296090080f88a36b3c4b356a51afa34190a5811c612013a9082ec2196978e485e002f08317c0c620ebe077981ea516ce386a058f815884092926e15e505485e3222de81d640ee7079581f481f8e07a645b38ef70783685510553339f82002243978b488b7045d824781dd60b676f410bae45c3919782002243978a484400443012401d6c0b6749b705d8432d2f0f1177c0bbf0617018601e9c8b671e2182e180b2005620b9027cc85794d5a91a0c8d07058f82e180ac406ba0b0105485e0ca2a98153e3c3245b3bc01842382c690b528bf6308b040042ec22d9c77c23c205e132ef711d2c0766078f88d750a58efae080085d85e0da259c09683bed13670f46074d01da00f123c1a058fb3568c6cbc0f9e0183d1c1e8c0e9a03b403d2c0f120b670c6c8f015163e236019948cd600ac4356911ae2d2b4778e24021e950b1f1cb1983e85b38f001163ee9d677f0852c1df18efed46baef7269268efb458fb52382002176177c63bdd44b3812d01d2c0766078f8efac136486a259938d47842f88d75096424030793a16400ac40ad677bd040042ec22ae81576059019948aeb9a49ad5a9163ed5a60a0438a245af8eedd16f40eb2077383cac1f1607d207e383f3877788b7307dd22c7c6ad23963778b0562056b0ed4c2bb42b5866b03b533e7106f00737811690c5c888a061b8b0783c222c7dc0b41384125cb001199d0b1f0487a32d976f88a5a0298014c40ea40ea703b603b6c1e3e0f8603e301f201f3435691dcf2d5a87638bb651a5681e05772e0b731f15352303c0a14b016e60f8a5dbe83d190a90887a025902add1c568e2e46df01b880dbc072c038208e98293e32c609d5a26f91ecc8f5a47b72789c13ec053403de214f8147c378272bf3b6c0a913b64445b01d180ecc0eda076f81dd01ddc0ef61cb18d5a476d2352303b222dcc6a4e1dca1356217e4553355d9db281d9116e63b540ee524e508013b4d443f83a381d2c0ea6075583acc0eb807601cb18d5a476a2bb561c17074885b983abd66b00b8602b139a39a9181d2116e635271d5f05d8432d2e9a076743b3945df02efc0cc00eeb07a72b2bd6ad4886a068323c291a0e0b730363078947ddc3af9271c10010bb0ba751d92a2aec0abc0abe03b701f040fb0080e05dd83d1d72c63965443501e0916e60f9f5bc113a7820022439763c88b7045d812381de6de82170c05627633085f1c1a8d2b5ad9c1001121c85d85d47a217c75368967025a025a812d60f1e079b8201c080c0bb702ef01e2546bab9630435014b016e60f27425902e5815ac1e254575a1b191b1c86c944d7013581a0e0d0a034481a400d520d7b06c381b401b4c0daf068d8347c1a9c0d5b06bb01b081b3e06d2035b051e87548bac90583a2228759c078c5d6e0694c2d0415210cb4863a465b892b40cd40f1642aa229c814f618d30457a226c6b762c6a121ca0480447a12680930283a0a90865a47ff830dc0afc3ac050a3a19a04450187a0a90865a465b23ffc0b40baa8078b21879199e0cd602aa2283c14f6078c453902add45d223ef0c0e838bd199c8dc716f781ce031641521682409ca429b08cf91cb2160126948b164445030dc0c48089b157408af9d428ea5446c035691ad9ad5a9a56c1e8946beb56a45b9834196da81f12750c8f1e079b8e58c6a460576477da2b5816e63c9e750085d8432d2317c0c620cbe70db05485a918e9e546d61fda45d7a2a998bf41e881dfcb4ad0259352c877303ca80fa20fcb0f90a3d2d0d8c8d8f468381a181a0c06ca035c38838200224390cb489ab052b8e51d11fc33091d23a2dec0b7c0b7e05bf87c850fb886c646c72363d1a0e0d0a0343035ec1b0e0d76068d01ae015ac3526458b2211810d68aca020a058182ec21969747c8c5f0318018c41f7ea0e850850d8782ec2196972ae3a334617818601f768b96056b016296da835ee121c865a5cf2a296c0a5c0a5e052f81d441e3c07c10245024680f88840042a421761172c0ad605c3015883c4a86c646c72363d1a0e0d0a034301a380d2006a906af035ec1b0e06ca068d8347c1a9c0d5b06bb01b080d7005764575ae7dd153e39fe02f1217e017e41e76058d216a5108c23ae080085d842f702f680b408a0f041508cf82002176173d805e242f702f680bd809cb02d022c1d1054223e080085d842fc017e8163484f10423045082002243973ac8440044302e180ac40581435d235d91a0e0d0a06d78363828f468966ad239631ce88e3fc66b0e73a080085d8455d39759ce302e180ac4397a02bb22bc915ac36f2667704004487217610cb48b8602b10e5e8734614991bd0220a8102e856c042302bad6de417a6508ba1b191b1c8bda06838342872ba8d2b06bd836bc1aec05f8058d22e6c173404924330a1260aabc10010a9085d8432d23ffc3c488b96056b01b191b1cac680575a341c1a140d7b06c381b401b4c0daf0699835d80d8406d206db851e86af808174423821180b528b1a467302fc8189c866142f12192518e405ec029f0879912bc1761176e05de0793a2b59caec10010bb08fff055d82ed817760f9f4575a18311b3686ce468381a181b5e147a634b241c102f04005cb085d886b725bd899bc2ae8157615da0a90976f63530fff199482bad0c188d9b599386ce82002243908b808bb024703bac0ee28ad605cb02d391b0e86c44683834280d8c06d8471b040044872e294719038be442f8d8d86f5604004200a17610ba238fd03c103bec1e1407801ab488e304d18a86819948cd60170c056214d9a156015542a8b15b703bfd137c8e064703a1c111c148dbe037001b881b8e06de0373038c80de007280457a16f1113605a21c7f852646f4088bf041501198102e842202b60209915d684215b79015a52f4ca11745eb81b1918e605e246838cf940bf0551a1afca44b1aff086702188e3e10f8207d46f73040042a4217610ba20afa05c3015884d18a86814d9a299c0ab00aaa15458adb8137c8e0a46e381ca00b7885a21c6b0205d12ce096b078f03cbc0f188a4602320de81141c94995a060d5a86832342d1a1c8d0703430343c0d7406c10363034b81b6406c00b900df75002c17610cb485e002f08317c0c620cbe075f03bcc70ce3c3a715a0782077d83a3c1d8e0f0a03c002e180ac42002199482bc90aec8ad61b790cced6abc5e9a0800890e5c53222dc08b8048e0775b7a79271b1d783ac03b981f96e216121c865a5c40a2de816f605be03ac03acc1dcc0774079501f180fa207e207e582d9c163e0baa43632363d1a0e0686068301b280d70388307a5a295c6ed40f075255326b8f8b8d5a9889c2c7c0bb0865a5c2b217800bc20c5f0318832f81d7c0760077983bd81f340fce05b38e19c1e1c852c1bb501ea570d221a15c31356a82a422a9908bc100170c2886702188205d4214341a0a90a049508ba1b050d8485510683834281a0c0d2b069317b58200224396f3488fe05b50e058705c37ab1c178e1250e8c0eee1c1bb5238200224397080880f02040247c1d6c074c443523889c1c217610cb48bbe033001f201e9c886a60e5326b51af8d5a4080088670218821a80f120f47102f0a57704504004200a243d103c087f024b03a381d2c0ea6075581d70701ccfe20800b81943a301d981db40edf07770d5a449cad48e701a885f1271b26b820023ac81dce0f2b07c581f481f8e32ae5ab4a4e58200217616f5a37fd45df02efc1d6c32b64433810c4102e8d06468382e180ac406ba2e41040044872dfdd08800886048fa39682002df6914b40f1e03e08cad110ce0431040ba8e301a0c8d0e53462341c1a1e0b8602b10a1a00d8206c603600a6cd3c4a055805550aa2c293207b64232059e82002b2786ad237d3478f83e1849cacaba080085485935a219c086237b9040ba8e304d18a86814d9a156015542a8b15b701e3132962bdc0c9981190148c121519fe012051e4e84741e37040042ec22af84718268c54340de815366846402ac02aa855163dbe0800890e445b822ec091c0eeb6f41048043492349d1a0e068606d78363d1c6c2e180ac4219742cf251e925a81b060800890e5bbf222d8116e08bb048d812381d1c076c077383bac1d8e852c05b38dda81d9eb78010d0a217c096432fa03b8a865d3c4a969228f50548455321979bb9a14b0695a878205b383bec1d1e0f0a03c00d5a46ad47f6a6c9e89ab1bb782d9dbb4c21fc0e8c0752075903a3d47b4daba6e7437555bb2a576c3b24577c6ec495dc0e913760443d07818c0b21b790dc286e446df01b881b940736039e01d041cbc517a6e50373b1b970dd0d0fa40fc703c22d5a40964332919ac0c44d170c056202bb22b586de436ff2f4d090f5ba021259b504243d196cb6a04298014c5b8dcdcd8487c243d10be37281b9a224a81256daae6e5c372c43ae01f201f8e36ae1e150ea607c5b72a9ab48d9adb91c29686d5c1e021d2c0766078f83cac6d5c3bee121e8cb65b8b0dabd0a600531075383b6c0f0284b20b0982add2a84db820eb40eea03c2212c8665236d9020021521170c05621b7f8cc912f4c8baa4683833ec153c36f219f2a34c815d6a41c021208178363236391a0e0d0a06bf01b0829320b3b42cf218d0117e0cb359dc048682a4233ec28f48daf46d92341c0d0c06c1036301b441afe0baa4a4c8cf9566940b3b42cf2119831d41c101cf613ab5b3609be86d7a341c0d8c906666523358056b02e5858d0db4a1a0e06c63c4b040042ec21969170c05620f12a2bad0d8c8d8e4683834281af60d8706d7834cc1aec06c20369036dc28f4357c040ba211c108c05a9458d2321819cc0bf20659219850bc496e305ed08c683d74daadb504cd982756b679137d07644a802cd981bd686f849d5a26f91b7c0dca0396039f9b36432d96d120748127e89a3150d029b342ac02aa855162b6e0ca58af70137c99330b7e832cd0e08866e0371033391cde11a30c5904014487acd98275689be5b3ca221c088804b20457a37790de08dbe037101cb01cf6d9b20802b3681b3621cf11cfc8dbe06e501b781be406f808e3012196a00242e47402eca080085d8455d02aec0abc0abe075583b7c1f0c07d20202020381776078249e52cc2428f48f9f46d7a1b6126d68d070685015580ab006c1036208fbc9a8c10010bb0b567442f82d9c6c6c3630455d02aec0abc0abe075583b7c0f820f8603e901f500808080e05dd81e09279484b2099184dac7cfc1001121c844004430247c1d6c8e5a6c428a5a075303b681e3c0f8b03c021e896ad48d0642590341c65f406c60f1287c482ec219696c1a8bbf0617818600eb80eee03e403f1c1e9c8f0a5ab521a1109640d0a197d01af81f768ad6269504004487215210bb0b5691ad9a12d012d4096b074b01d981e3e0f2b020302edc0bbc0efb43c4a12c865f40f27456b0cca4170c056205cb0789115d6ac68036323639135c04d60683834280d1c06900354835781af60d870368036981b5e06c20369051e86b92b5d74252011410a82053e0324b5b48487279d514ce222e024921288113e05a9451503c5d190c0f1b465922a1d1f7c19691634b5bb46730189819d40a2b078ba79d51e368a67054382add45d2d02e0a908fff06272415009e0864902a0023ac2d4c10010a9085d8432d2d5a81dfc8f4603b401e981d3404b2197d03d2966b00ad6199482e180ac40b960f1222bad58d006c646c72363d1a0e0d0a0343035ec1b0e06d006d3036bc1a660d76036101b481b6e0d1a0a3d0d5f010d688470423016a516348bf20c22a33980bc48649429f0c1510cc28a6f483704004487215210bb0865a4415010500b408b07433402f68428e866142f12d05c18940c8f0d820492918b84008685a80018c742d9c6abe8eb2079583e2c0fa40fc70fed07a69aadb5479a0606c698d2a88618e9410010a9085d8455d02aec0abc0abe03aa03aac1dbe07c107c301f500808080e05dd81e091e8e93ca455321dc8200224396a82880f048f83ad91c5415216a728f1e07c701e8962fc8aa60fd79a2596578d4d50ecc1fda0ed13532077f23becfed412c9a97c19854836178a6a588e96078fb52a92858c9546a5032ff5e553329056b1f3885cb02b5848f051660b6ccbe61ffe0502028007a89a850d435963410051ffe072c472f25eb432668dbe06e503ef909840e0603720d2ac104c84de44cf8f6a8703238291b7cd4060dbc86e146df01b880e7807413be5154f48c795d282d807e18a73b434842d13b884df21379130cc1c6196c8af3471b21c711c748dbe03710371c1cfe0e6f039f1e0a918fa38d91c6e871c471d238ed1b7c06e003710371c1b9406f406f901c001c3c0e77073f8379c1bfc070e0717039bc1bde073e07058316d275689be44c72d33d16ec11c6024321430beb432d969840cce433c019e82d2a8cb2432c216e0142c0a17051ba5ba847dc243d196c8662029d018f0459a8cb342dc016e8194c8518051908b3d3c7a2ade16be05b8128601f793c9a17bf693d32790a91052c052b8efe84872d265111c34a3092507480783342b86c7836c9a28c10016932b0544223023a840bc2e1866f82eae686a8aaa05559e708200224392ba4889f044f052c424942c7cfed411b0121e8cb65a1f0905c11ec18130242237ad1b7c06de06f9037e82fbe347c055ba151015143469049723339171cd142121e8cb64555014e814e60cce449722e7829a6867808f72313c08a20629446d0fff079b21a0879f423c9190c1638bd34243d17648cb6436f01bb01be40e170713839281cac072c073f85f7c6854092e59ed233390be40c7e05eb28ed844620bff0a952427858f9fc0865b21b781be40e170735039fc2fbe170c59ed23339236a06f6463f01b80476c0dfe0392055059eac386d0e1c8dbe037001b781be406f647710fff028107ea864f341e8396039fcef9437ad0df08dbe06e501cb01cfe0e7e3be50592465d0dde4378236f80dc406de482304014487a1178117c0ef7683b0b67058fb3029a02a3bf83b9212c8676c1212163e0b673fb51a2d32a308ca317911c60b860d040194c32ca0a9085342881090f4527188e84ff852b99fa4341c6bf438ad1c5c8dbe037101cb01cf6cff22fcc32ca1166845a457b22bdd083c77260b6c8cb20a908a6a44010a4f06592778c659c2c7c0b6cc632196c870a073fa3ba8c6c81169116684014487a1124112c1078104d061c0cd906460f3b065682ec23ffc160c949d0b03090e432d22e6ca49476f06574198518d4178a0d24a13d1a4f05d85168065a855ba32d90a208a1a463f0664c50548ed04c5c2ec9183e0c2717ad065a45d7a4f885d74405d1cfe874146df01b881c0c0e5b3c55077c45b70ec7865b233bc19dc16ba0ca2896a196c8cf6067905ae8200a37f80e1204ec44eb220ec26341be11b9439fa1bd6a3e246df01cb11dec32d91cfe16f8444704014487a11a811ae092e42a202add1c568e2e46df01b880dbc173746f702099085452920800854842ec21530153c147a4ed505b581b5e8db246d9a341c0d0c0d0f069d835b81b2e223811a307b48136c84da5121a2e9c67068832025e081e8577410010bb0881744bf2213c0be22bba16cc919e121c9e4642e601a491a4c8d070685034ac1a660492423124108583a20b8467c38191c148dbe06e3837c81bde11c6090d0e5b4a079613870321c111c148dbe03710371c0e580e7f073781cf8238417d50c590b0744e5061e83652912c6cbc4cdc631c3194622705d850010928840320baf45d72613d1a0e0d6e402505d842b302f6859dc626cd294553d0d8c8d8e46c7a80651a0e0d0a0343035f80d8406b8666705d842b1015d915ac0ad70c8f0178917b4845e3e7085d8456b02b5c323c05e245ed2049868506c4831c08cf85599d7586b721ae11a0e068606c782c7d93ac1910330c1969195c8656463597338635a25989ee0b4e82ec219691a0c8d0b43442341c0d0c0689036a036c81b341eea06572195918dc0c6b45950c6e0bc505484231220185b9a43d87ff81e680f940fae07ff8140197743ffc65f60fbe45b98cbe926805f7e41bc1522266e82c216e6907a1ffe08fe195f01e680f940fae03f201fa464b20fff197687f683d4426ac0a90b06942a8829181ffe32dd07df29024634431a558e921a181a160d86036731b6820021688638e933718c705e990d8c8d8e4683834281afc06c2036902c9c645e85d8432d22b28118e0b3f42cf22f680cd218ea137c9dc509bd17ad11f321cf957b88dc70ee2a35082810c9bc656232b4195b0cab91f540fb264d7061607eb326b852d03e3c0f98c89a0f220f33079db226995523c7c0f30079c63fd0bb2465b2c96464e6b28e1935a17a418cc0c6703b083bdc0fe0868206150295c0cb0873c439f236f81b8e06de0705060586522c1a60b2278de0a908a46029022c582a422ec9196c85e80619818681d740eef07ed21a0818540a57031621cd91cde8dbe037101b780e0818161834a29180a400f734a330f7e8695836bcfe04c9c064d69fda1e9f1fda0f55079603e303f180fccc7fa121e8cb65913229680a620532075383b6c1e3e079107c303e1c0f8c07c8192c83e7964b08c2a64ab307e0a910ca7192a2295c3fb43d1a080085485834ab278638e85510523014800a48133718c703db90f788f4659168c8d1193c0f8a58d2ac6a50d0c06c646c301b381a0e31b502bb22b28102ea4e1447382cbc24041001146e847002402231c102e8562405b0e1e470fa36f80dc00e0606df86058a33410050a908bb2465b2c7f912cc04b604b7025bc0f200f2603cb03cb81e640b2b1834ac71d0a3c0a4602900149014960606078d21e390f148f3e44dd21a081c0c8e0a46df0371c1c3c0e7f039401cf860e022cd572c0a3684872196963ae8b7e05bf83ca80fa207e2032e07c850d8c8d8e46c7a341c1a140686068301b280d8406d2069381ae063be31135164015210bb0b10b5024a68b9148cc68e0a9085d8433f01544120c98fc5024a119189ccc6811e560f8b03e903f1d840410010bb0b1a218d2a2bc90af08686056d02b6c1a160d973f43040042a42c1a5593c0551099b8c63815e485785889a2b280d9488174683821380d8c191109011f384200217611ffe057405f982b6c0c18881745ed0231c090085a4167f0baf45d722e1c0b8889661a5c0d8f411d05ec428f0d6e520386b882002176163328aba055d81f040fa8511e0a90b18c43b303b681ddcc1fe0d948d97468381a180d8c0db246e30d0b4819a0b88487215210cb4b0fd452d8297c1e3c0f8e0245032e86256867e02a882a998bec7c383d14176162d28d0646872341c1a1e069206b701b040d8c06d103600241908c81e2505c301588164e0af2589c8b3b82ec22e180ac4314b0f68a2bc91a0e0d6f46b9235f80d940d0a0687880641a360d4e06bb01b080da406940f1282419164e08c70232081250c7485f005ef0272cbeec17616270057646b7235bd1ae48d0706850343c1afc06c2036901a50120c9e46023202c9c40928bda0c750400456b015b0102e88c7048321a491a4c8d070685035f80d840b270b3d054842ec23ffc621685240525868950d8c8d8e46c7a341c1a14068606bf01b280d8406b8036708065170c056202bb22fcc59ca1832080085d84579215e115940564040ba15b82f1410010ac41a2543632363d1a0e068606830349c0d7004824483215d9118e639e0bb0865a586c219f015660682080ba39fd0e828dbe0371038180dc20e5b18758c391185c0618345d054845258664949348fb7076308afd2b9cc1a51d2c079203cf2c1cd0c0c0c1703c4a60583c54078c42322dcd8200224390a90b072185423cbc100e079e433f0292c60e6954f4363236391b1e86c94683834280d0c06890695835f81b5e0d1b06bb0349c0d7006b60241224190ac40b860231015d909248ad604a302c9c41f886540635892e1161c058142c02223d09c809c70aa9054842ec2196961008c2e0617818600fd8867e05258639860fa8400526b01a401a560d7b18458c23d0d0c0d27035c015d90ad81f1a322d090e46bb8363c3ed816020800890e42ba02b1c162e88174227021280924848245c597a382a4294782ec4292d834c63f51a4e8694469521a181a1e068906c7835c81b5c80c6266e60fa1656c1a209a42f5a196c85d1064d03278199c85bc031e0cb3964f305182a4217614a44304a43c903eac593c305142a884cdc0ac420020d12a80650aec86c645f98341c31dc8d7e4a23090e469584440b6e45efc4a180906499b82ebd118e0b3742472f8b4303030a80c200c1a11dea1cb11cb48e5b4397239791b7c06e003710371c1b940dde06f3037dc0dfc0708070d838ac0e52073c0743837680e020e16070f81be81c1c0741070d01b9031b22fdf180c222fc603e179e1651a11907b9432d90a542feb055bac000199c863c601f0548580823d390a48056205c302419408e5c8259d6b7360802890f42882143944620a0a45438151009c2092e5800889715f62040c484f08962aa3090f454502a380a8c2c6b0505024b95fe62c9e0483222fc1434af140a1d054842ec22efc1e9c87be43da2675813ee8ee6121e8cb64555014e814e40a73066721380125c84a117e18b3ad7e2c243d196c85910f1babe690a542fb04555014e814e40a73066721380125c84a117e18bf1558d69db2064d0b95d593c18cc02310120108e028ea5caeac9e334f054842ec21969177e0c2f030c03d391ebc8524027e0675809b4a50950170263c3c9a19994ed59dd8917504018487a32d9156eafa206672889c0c7822121171024b9141425325167a661c23741005121e8a8e02a3024b9112e08b2421408a782a4217612f3c2d4e45df83d391ee48464048321a491a0e0d061284a2a9809f8b6ba581a2f86428f014a8595eb28e196cae7e577c8b2bc59d62c9e1651a1209120c8470045f811885ec8853a05398bda8199cae5746f921be91b7c06e2073301cd80e780e5b156a8b7bc3164243d1d0c8dca06fb024b90942b2f6196caf0b17a921cb11cb6872e46df01b881b8e0e1b071581cf00df40741070d06364199c863c5d4d040145d9232d90ba22d1b565ea12843b8e2f2a464f0bcb50e788e7b46df01b880dbc06ec06f901c881c940e560735039fc0de00e2e0737863640b2805d0066722add16bc8a870aa082f590ae22f0c104d0cb657942886832c43d291e4e7f6a0ba20df7037f0386c1c56072603948bc710aac22e9178028bf0ef94243d196c8ab7578b218f05e285dfe0cb08a2f0a1d0bb242e882fac0c7805c80250222580890262e106e909e5a368c9a05450bc011b7c0df2070f06364146e8ab7450b273b871581cf0156e86584c6ca2858449e37ce196c85910f810b6f85a9caea30f7b8bb5d5dce872c472da36f80dc40e2b039b01be818b698d932ad040145d9232d95b98aea54737239bd19e40a8e037001b8846228dfe073d820dc334419625da62ecb439e2522c73dc32d90e588e5b46df01b880e6c0741082e862e8200a2ec95d4a8556175d018b9290a85f4073fa3a191b7c0dca06ef01bf81bec098b441b9e378200a32d90e6c8e6e439c236f80dc00dc7070b839fc45e68de7038701d101c5e0cce441b888480c78046e11188658917488c08a42c32d90ab00aaa029d0285c5d120cce473fa1d010e828e8646df01b800dc40dca06ef01c980e6c0e73039e037ec1c3e0e4b0723037d80b28b24e0ba22e814396278891b7c0726039e08fcc2de4b7311cdea0fd5c5b2e72439e239e91cf68dbe037001b881be40e17073f81c381c5cb99a5c90872c472da1cb91b7c06e206e38386c1c5606fa03a08386831b20cb656578b3ac593c2ca34483222fc08c42e57055ba28690a208a0a431e199384872243d196c853a053983339125c867202508124929420d2b434c2341c0d12b2c6121e8cb656de219885bd82caf16758b88515542c9e1651a12095bde0a731716818b1597a84a10239024b959da8df2464d036f80cb08e660739ac9782e881cd91cde873846df01b881b8e0df2073f83a281c9e0e2f4af92ceb1651ab7bc1764ac9e02412241908e008bf16e48316d597a84a102390b3b519340a8a167aa31ec17acae0046df0372c1c560718055ba15a4115c0456025888ca5084209a7464304014487a17440dbc0df20c7a26364125c89a7055ba20990e2c8448037001bf00e5405c809410bb2465b219e11fb42ec90ba2059116df0b5395b9887364737a1ce11b7c06e206e3837c81cfe0e8a0727838bc31b21df242de219300cb08c7b05eb2313c47588aaa05450b72558d608bf164f0906862da5215189e76ee0e6c8e6e439c236f80dc00dc706f90385c0e1c0e2f0c6c994482a42b6d42ec415210bb0ace316a1216443e042dad45df894291e9c8aa6054f813f031cc24fc1ebd0401465b2b5395ae0ac6b56cd018b90e6c8e6e568ca36f80dc00e7f1179a379c0e880cce441b0884823741005121e8bb2465b217440c422227461f833390c9c0e7f43a021d051d0ca2e94be9832c91b7c06e00371037280aac054406ef01c980e6c0dda07258395c1c8c0df60497217400b788c5b42ca078dd112e060205af222c90852229e176485d1164f01209120c8470045f8b4640c5c8c5b4a42a889d0c020602073fa1d010e82a2e94659236f80dc006e2070d81c981c960e57038603918143485bc42ca0282916bc85440ba105484bcf0b278120c846403c601e814a1820dd427e0639849f83d5e595e2ceb1651a243d196c85d1164f0b3ac090489064238022fc5a388c7b031e033391cfe8741474328ba51b7c06e206e5015581bee0e1b0394839980e180df6050d2172014148544049721281112c0c475a272cf51676a11c965ec2ec91cdca21d037002f590e1c895617648cb642e88b2f5094204721676ab3d518f6063c05eb233390c9c221d073fa1d010e828cb24316236f80dc006e2030101c981c960e570723016f10ba0059416bd05d1032c232cd0a208c9e0387216f10dc0393a1e361fda0f43054842ec215440a48133703c4a51b85ed0943c59dc1001121e854842ec2b1411d0c8dca06fb0b2b114e40a73049721284597a8a9f02a8814904a140789079fa4cdc4944200202b10553d4032857646c72363d17e6056c068501a18102ea309034501118118e20ce121cacaf164f0241908c404924695a1a6158d08d070344852580d8c06da2dcd054842ec2b29c32d415210bb0865a4bcf0b28d185c0618128522a98d174b278120c846403c608d3c3d041a491a4e8d070343036bc1b1e147a32270bb245f30311d14e4190a0802890e4487a2ec9196c85d102c8878dd0c5c9dbb462da337c187e0c460314018080c020c06032c232c90c68064242de229cc0a1405a20497228d809422c53045921068104c99ad42e50b15c58d0049256358b184cd3c15210a4005240f430d2b434c2341c0d1206c6036d051e85d7424390d248d264683834281a560d7e036101249164e83820a90a50a47af227d83da4243d0954094f16bd0cb64667229dc0a74053c066f819b82f3c06584659a15210bb0865a5617018b10c5c862414e221190120c86924693a341c0d0c0d2b06d78363c465a8bbf0617018604a148f5e455324d98487a2ec90ba207364737239bd1b7c06e00371037c80e600e4f0497216f1094205a2064d82f5917dc856114e22243908c809064349234991a0e0d0a0695835f80d8404924593919085d9232d914ae238c13462a1a05498855805550aa2c56dc19330ca58af7057bc0cce429e0337c0cdc22cd55f6826f913749816421d018100dbc8bd646df01c601cbe056a17dd090f45d9238190e088dbe037101b781be40e6a0378039bc302c092e43162acdc457c32d90cc4af5a0e78873e46df0371c0dbc0e0a324f0bb255d2a38191c0e87044705236f80dc006e206e381b780dd807060391039280e120712039d01bc01cde07280c0b01650115eabbb55d8088585eb41005121e862c43148138413ae0a7a44930229d0858085657550bb242e88468d17cc05bc432622cd865b217440cf00cf313d011c282a42176117648cb642e8826f913749816443701b791b7e8dc646df01b801b8e0726039b039cc0e340e4b072385ebd52a4057202ca016f117ac85a2032602f5c0cb0863405f3018b119e60b5e42380add409048551052303dc80f18200202b104cdc0bc48ad70aed069246932341c1a140d7e036102c9d024c100556ac8e7f43a021d051b7c06e0037101ba41bbc0e06038881c980e6c073c06ed01b841cb62ad20c0b022bd09bc949f042baa918487a2ec9196caab31573236f80dbc0df206fd01c001cd40e770c0b0ac750cc40a77029e0337c0cdc092e559b21c111c1486e206e381bc01cde073e0457a18b1459a88a63b910bb2426f28e983c4e2b27473d239ed0dc006e2037501bc01cde24360316230184d5410051764a2cd4659a181013548ca6442b821680b54255e196c8cce558c8527d58742ec9196c8e074382238290dc006e206e38399c1cde073e55b704de51d30789c55fe8e7a473da1b800dc406ea073381bc01cde2436156a85a5431642ec955e68bc60603088590e748e76437001b881cdc0734156a862c8200a2ec9196c8bd644d522fac0be808571166a22bd0cf006f25177862c85d9232d90dd20dde070301c981ccc0736039e0ab48199caad503162313c0cf00bd645f5865885d9217d0139e311e121e8bb2465b217440cc40a77029e0337c0cdc062c5166a32cd0c0205bc45eb216a816ac0987155ba36fd0dc286e00371037ec1cd606fa0c58862a8200a6058104ca43609bd04014487a32d90e588e5a472da39791b7c06e00371037281bbc0e06038881cd81ce6073c06ed039ac0df406e40c0b022bd09bc885714a9040e055228662029e0337c125c862c4453062a8487a29e946a609260316227ac453c32d914e4053a153c21cb11cb6993346df01b88130c0a17073301cd80e780741062388b35199c86780c590bb2553222618142e04c205eb2a9ad1cfe874146df01b881c0c06e14ae70cb646672a960192e1816032c25e7d485c174432962a580c0b026f91c0c87044705236f80dc40dc706f9282b82e881b791b7e86e146df01b800dc40e2b039301cf01d1606fa4af90bb2465b21744536698164437010e8115c06de46dfa1b851b8c86e446df01b800dc40dc706e5037981bee06fe070301c201c360e2b0393039980e6c0e73039e01c040e640e6b037d038380e820e1a072f02add2f5e8a7b02de2a7f5543085460543833391414063c1166a286d1936574e176484e11506226dc5370097f05eb2326c518a86584301018f0a06c2ec9196c89ba42750a809178c06040c9ca196119b4311e17648bd644d5231ec193c8b3617648cb6446f0a7b81374a95205eb2a7cc2a82199313550cb642a3027a8199c8c3e0c5904004487a176117648cb6425c0a6f50a8c0a87054583339125c84a042e10336c19bc22cd4316232180c02103814e00a71153a084b404b583c6d145684640c658d5e82a4217610cb49dd714e322a9846728c2e061905f947af42ebd31cc8cf21ee4078c0bdf89430aa7c1521148c05201ed70bb242708a6e0131ca87f17ad0bb2465b255040be8195b199d040145d9232d950fc298f42ab0636545d20df246f9a1be91b7c06e00371038180e6c0e73039e01c041cd606e1026f226f9293e23a60ee28789c52a409aa45eb210302a820beb0b67a33390cf08b36121ea8a9147c2a47052e28e064703a1c111c148dbe037001b881b8e06ec06f9039a81cfe0de7037e01ca80de00e2e073781ca00e7c08af455ba12a4518628b7125d0bb242e88137952728dbe036f01bb00e0007220725039a81cfe23a60f1381650529608af46efa1bc10de486e00371037280e54073a073d839c852a409aa45eb25c353a5c2ec9196c8bc6060301810442ca6450c5904014487a2ec90ba208570453a26a9095204aa04a78181018140ab745af038b90dc40e4f073da3038200a243d196c8dde0715839cc0e7808af455ba12a410ae04f40453a37691bb686ee437001b881b8e0dbf03a001c081c5408264f13826a9151e8987033122168487a2ec90984098605eb2a42d1b7c0dde0703038ac115e84de4f1522add095209a60268253d8200a17440dbc0731073f877143c5488264382238290dc40dc7037801ca00e7c08af4ef9210b0518a16f20802890f45d9232d90ba209be4c96838191c0e87044705236f80dc006e206e381bb01be40e170398839a81cfe0de7037e038c80e540730073381bc01c5c0e6f039401cf8115e8ab74254824b9518608a7545ba103010ae042c0ef9215a80b78a8c505eb231ec2a820bee51d90cce8f1e0326d166c2ec9196c85d102a3013d8199c862c466d030f8459a8cb353d30bd68200a2ec9196c85d10453a103011bc04a042e42336c19bc15411166a469c31645b8c513409be47032381d0e088dbe037001b880e0c07090378038b809d4995f115f0bb244bf8130417aca88b436f21b851b7c06e2070301c201ce60e0e03a08402d440451b0293e8e064703a40c01b7c06e00383039fc0e12073a02708554510b410050e588e5a472da397932668dbe037001b881b940dde0703038ac1bb406fa03720137931b208af455ba215c09e8909e080288ab022b01150506e872c472d21cb91cbc993346df01b801b8e0dca041d81ba41bbc06fe07030386c1c560e66039b01c501cd60e1a037201379104c899f02688269814142838055baa10509d0062c4cad862a8487a22694dcc8926049d82618459e0a8f4623995b84e724368487a17444fa4a57a141522aa8127c0a72044d21308137ca5871c0d0e8a4aff2825538ea25fc0dbc9731137d04014487a2ec90ba227fd436f236fd0dc28dc646df01b800dc40dc70703038ac0e4c073c06f501c501c960741072381379137c8ab74ef9216501076098602de2226917ac8926064d8269809a404d00605023e845862d7a0802890f4f15238191c0e87044705236f80dc006e206e3837381be4070603850385c1c4e0e7f03870399c0e880e2e073781ca00e7c04e0055ba9f60104c889a4493024ec127e275b462b09d95130c89560802890f4261020e808901970143504014487a2ec9196c85d1136f89be44e3a279f4206020ec089009be470321c111c148dbe03710371c1be40e330391039281cd40e7f0717039bc0e50073e049721650156e96ea04ab02a2c151c0cce4aa082f594f4a062c466d08b3519668c9b0b790bb242e885bf52556060105af05bc8200a243d196c882653c4236f80dd20e06071585b3d113484de44df28e98156e8c56033d024fc134c248c0315233392ed039ae121e8bb2465b237381be4070603850389c1cd40e7f027009cbd124c093f13a5a381d0e088e0a437001b881b8e0e6703a2038b81cde0728039f02add4eb68c5613b2a2f98187c22cd46790cce85d9232d917ac8c4744d30198819b404f81166a1938547c2ec9196c85d10316219e823848cce42de219c518ec0bd64603018a00c040a8f423e085e85d9232d909bc89be51d30269817ac8beb02fa09cc0199ca7390316219e80cf00ab7432c283f4717432d91cde873843710371c1cf60e2f1166a33c855bc5d3caa0c243d196c889a449721ba91bac86e003710381c0e2c0e6e06ff826f9474c0ab744c722a382a82333a0802890f45d9232d90892149f444b020991c0c8e074382236f80dc006e206e7037c80e0c0e6a073f81c241c5c0e6f049722add2dd40a8e05458333909c206220aa0827590c588bd64a360180842f41005176486de46dfa36f80dc006fe0703038ac0e6c0e6b026f226f9156e883b1373213a0098213b20c590bb2465b226392d9e8bc6033d027a831541005121e893e136a21b791b7c06e90703026f9139c083b113526ce46df01ba41c0c149f1353089a8200a243d196c85d106f9037e81cd40e7f049729ad50892149f4b71829dc104c87044705233390dc40dc7073781ca02a3c85bc447b91ee9353022690dd48dd646eba1b800dc40dc70703839b81bfe0e2604df28e98490e29ea08028bb2465b217441076041e04df2381d0e088e0a437001b881b8e07120398039bc0e50073e119d029e90c5891ab4337016f1459a8bee237f04014487a976c4bcc26175332a1560127c266b0ee704f151b7c0df20497299c0116684510413220ec089209be4703a1c110dc006e20389039bc467418ba1bbea2bd4370013a40e248cea302c843a036f28c9011348dbe0dd3090f465b217444c889816421d022a80dbc8dbf4370a8c901b7c06e0037101ba41c560726039b01cf00e280741044d22add0c5c8c5b4bd7a24980cf405bc4941a3339193c0cda0cb1040145d927738278a8dbe0376037c81c2e0e1e0713839a81cfe18d90282098a50dc40dff03820527c09bc89be441d82639104c85f4042b88af4459c1005121e8cb64378038b81cde08b3455ba18b918b690880254819e8250688a743152215c10ac883a4c1226120c0b04f153b7c97ce0dbc86e146df01b881bbc0e2b037d094c831b2951e121e855812f9a605910dc06de46dfa1b8546480dbe037001b881bbc0711039b037680e8208b243172422046748926114f1dce022d2377d0de086f2515ea1b800dc40dca06ff01c101ce4149f4681257a12ec897790ab00a7212b9210e83b9c95264aa8a5b8421d1e28872f291e8ee841005121e8cb642e8896404b708dbe071581c980e6c073c09e2a18b918b69816420d022a81b7e86e1519204d2511348ab7437001b880b788926033d01c500e82128346672327911a41005121e8cb642e881b780dd80df2071381c881c940e56073f8605831b205940f1521c111c1486e206e381bc01c5c0e6f039401cf811668ab743172316d21101df24254819e80b7892834453a1740193c047c02160b5e82e882aa814e40a73044d210e83b9c13c54f15236f80e088e0a46f9039fc1d1406e206e3838b80e50073e0ef928ff42de41ba50dd48dbe037001b780e580e070c0b1e2a82e8895510ab00aaa0539814e84a5c8dbe06ef038ac0e4c0e66039b01cf008b4862e462da6059188e8dbf4370a4d25130c06e00371016f132660e8b037d01d051fec243d4a7489260258895351cbca47a3119254746df01b78302c045a52919e2a86ef038ac0e6c13c5445922add18b698164437013d81b7e88a743700dda9297236f81bbc0e2b129908c8510dc1dd0278b090f44af82add095222ca0802890f436f037c80e5808264c0b024b908a21e2a422c28c88382415210bb08e9603ae094390aa213370d12a80080ac406c6500ca15d91a0e0bf306bf0178917b42117456b191e8bdf890052f9415223fb43a6a42fc3d3a08009ef504db2136943ba86944687835c80af08af24427a04f82b885ae8615238c82c883118089824f4031728105454c84524549060611dea63f50e588e5b4693a36f80dc40686071f838f81b1e057c05d7a1708ca6c219c0862205e121c891f473b040042ec2205d41ce8adb05f9145982c82396870304de8c730100149968d0703490637d09048696468501af8499808174c8b1f608563a046820021a401a560d7b12608205d158e04460f8d2811cc93424390ad80b1742c5225280924888e05c587d6c5d7c19690cc28b9a334d18d50bc50c6f031b2316832d25e3d187606614675130782a4230ec14dc272e08008ee6079501f443e4286c64433810c4b58434191a168d07034301b181a5c0db2400b07d1492505484523180c83a021d090dc00dc7070b0383cb8143b981e5407e207e583f3d315e7c86176486fe07438263917d619c62a82263a141e8d5a46ada341c1a1406ca06d508b20657410010bb08abb03e8944e86e501b90c0b4176115b4057845f905a682a421530153c05510553051e92dac0daf436d2341c0d120692034c01209481a241a0848913a08008548467d01530153c05510553051e92dac0daf436c2341c1a1406920363034e83c4893ff4473055590902844e0415081786832342d1a0e06860363034b81b647f0217648e06039e026f919668cb245f591bf837101b84bf0c8f6847c423d242ac23e984d52261c180c8fca0802890f42060215c115e893e11350401465b28b0c484e89a6042d010b80b5c8cf20ca504014487a2099107608af425488a78a0885d002e8c527e47c48f4a112c128211165be60c380c720cd905b03c4b0ab74715a38b91b7c06e2036f037c81bdc8ee20a90888e029b049c8200224393b8e1db3092506924693a341c0d0c0d2b413123bc0d110b732e190b7347710baf45d722e1c2956525a17648cb642ac014e847588cce43260313c0cb08c7b17ad064c0cb1062c466f8c47864d0a36839e239ed1b7c06e206f9038b8c0bc1558238c981d29f50bb24659a32c918f646fe1bd686f846df037280e580e7f073f121591e6a3d28bf0a1b790dc286e446df01b881b9407362f7b14c20485a11e823fe1213242b23c2101c05f7d0dbc86e149a4836f80dc4062c439e01d04beac39791b9406e42fbf0c9e047b0a378a0d8bb28344836682f1476ac6674132026d45f7cb864229c457c243d15545df62e4e08db0b430bb2465b2198815140c47450516e58487a32d9156e8a73029d18b885390ab78200a2ec909bc89be42680267ca3f432cd1964860429450400448721100110c0490075b02d9c170c056202c0a1ae91aec8d070685036bc1b1c147a46e30591115822fb83a622d9c47008daf46d92341c0d0c0d6e06cb87b491b9c51e846f49ed243652341c0d8c8dc646e286c646c7a341c0d0c06ca035c02bc90ac87ef20cb48baf45d722e1c981c41b458b451e91b1c1b191b1e8d07034301b280d701ed20c851fbc832d22ebd30b42eba46ae10020f44886a0f01086a1df70400477f23d1c0f120f4b02db010c410ce5bca11fc5b1e17648e06073316d8870504de82a4216404636a002055307b484032553e10d405b6441f040042ec27b482fae09b64da284da85d926058137c93e82d9306c651770d8f89e30cb682a421530153c147a4b6b036bd0db48d07034481a480d3062b20a0479ca0b1c7f02163e83761b2e0dab464b05560c6ca28e92e6437ce3dd432ba0dc297cb30c706e20de1040148e8890f8200a2ec9157e05600af50590409d05484537030ec336410c8caec17610cb486ca06d7a2ca823504a08487a1cd91ce48dbe06e5037c80de41481125d040042ec2342c1b2e081744bd05e282de0cb2839b21ce11b7c0dc706f9038bd171c32782de478c0302c22f346df037780e6c1e374ba6148586f9039fc3c6e9953290b0dca1ce50d070343034ac1a4e62b2106e262e1cfe8e8646df037281c560df60c6c8ab78487a2aa80a88067145c7892e82ec219691a568d2e434c2341c0d0c0689036a0365c0db406564657218d9165c14e80c78143a0d040c2a0cb10c6f0330a321c2f1417610c120c0e0bc507c04a330f768487a32d919ec0956151f0bb2430722b186ef21bc91b7c0dca073901cb01cfe101705d9231690c5c85fe03090bd683962396d1cbc8dbe0371037281bbc06fa037206058f1bc893908a20401439b239b91ce48dbe0370037280dbc0df2038f01c800de408264f1ba15f008381612446632da0bb0865a46572195918de0636064501918eabc10010bb0896603a503b2c0f200f2603cb03cc81e7489de0f8207d1264f040042ec212d01e3c0f2a0bb625e48993c40cc993c4c9d1a568d2e4697a341c0d0c0d0f0351035b81a160d970f69026d909b4a23d02f1287d4ce6c18f050dc2ec91ffe05e8075d03bbc0fd48fda4341014090ffc19610c20769e134e28ea121ca2510cb52254121d0bef0bc50c7b0a210d2b034e0129824942e5c0b984fee2e6428de121e87364737236f80dc00df2038301c24125c84e1053b04ec82ec276c04476223d02f1287d44bf41001355c1762080097e444bb19cd86cb87b48ed841c0009a8688e0c7819620d000cfe199d0ab74287228bc505424390a90893202e2029bc14d4793a0a68272a17648cb6461f81884bb3c243d1be40e17070f024b90a086516196c87364c84a36f80c7865c60d0c0d973da50cb6466721908192e19620c42063c05c786718c63a20d8327051c82ec2630c2fb086ca46cba36691a0e0686034481a481a5c06883159053602e2049c85d9232d91866061a0665819981e168c5a4259014b1054410010bb086a406b901369136c8bfb04190aef8487215210cb485d202e202e1c2de8124a293415220bb08d6e46b92341c1a1e06ca036b066e02f147bec200415210bb0865a50d0a19f00d0421cc42f00178418be0cbb07798176817740fdf4525212582ec2196943788bbe05df832fc1dd607ec460b8864408008af242bc22b1c3ee8056c102f054850daa29281f9e0fb603be01e79012c10010bb0a1ac455d02aec0fa20fb642bb2305cc18486a51dcc0f2a409d21a5109c08095431c1df20bb08bb70c0f01df1012c1001121c854850bf210240814091e077583bcc41bc7b92344a8b8602b1046486c74341c0d8c68960d70868606c79a2582ec21969182e1d4705d7a2eb91714185902f121b291b2e8d07034301b501b6413e10cad040042ec285c515740abb03e881f500fb0511e1a0e06860695836bc1b1e7f020800854842ec284b112ce096a074b01d981e3e0f2a079583cbc1e6e0bb7109c2329c4280851e02a882a68147e0524029103c6d1df6878c428101588266e1a2542bb21b191b1c8d070685035f81a9c06d210a2a851c422e8ad6164f065a4334063a84e582b581e2c8f2745391e708bbaa1a891a8e8d070343034ac1b5e0d8f400b054843cf219f814940c173b49052c0cb10dbe037101b781be406f00bef9e3782ec21969404c8c5f0318819784218845e422a848a4210243a322c15da08008c1706572678c0da886d646838343c1a0c0d72101608178d12a4a55024c1001182e0cae4cf1813690dac884f0687835c82bc41521153c84161a0e06c140930d2b06c388384249483c941f88b8b04458812511960d864ab4049c83710e7b848722e18409286c143612341c1a140d2b06c707884249410010ac420494360a1b091a0e0d0a0683035bc405a205e15ac619608008d0606c38205d11ce0adb0b5108e63b8d05c402310b3e82a8a0c482a42149040b82086106202ebd175c94461067a81e51a0e06a2103fa6610c6fc10013fd408174c6fa50c51a0e069443650343c3da406a43ffb054842a602a7828f49daa06d7a36c91a0e068606b70365d03fc15902f1434191a168d07034301b181b640baf4fff8bae82ec2829c3ca61fea104987b480bc4856415e5208b30c9209f4695a34b91a0e068606b70365c3da4825a41261ed2104b235b90d708d070343036bc1b1e82360bb09e530fd80af283652365d1a0e06860363036c8175ea08a175d1a200e6d090e432d22e5c0b9850a21a0c8688468381a240d440d6e06cd017613da41eef026d215e117f6178a0800890e42a4219691a5606ca06d787b4828f40baf45d7281a0092485c6049b8198519d681820800890e42a4219690910094b0c212335c0aa89daa06b5a7c744db410010d8c8d8f468381a181a0c06ca06a381ae03da40af2501e826d91064205e404a9f170f90a1b19315a80660ac4797a12e45f962ab835da08008692035d02419105c160a188c044c0cb686550317410011a8e06b8026d2213c2bc41cd91cde8dbe0371039fc1cf60b73242b0af245d7a2cd865747dec200415b02bb410010a908a4a060b82bc9106426da3f3e7f6a40041ed2100c8807d1a56a01c3fd520055007a36bd158e0d0706b70af282ec21b191b1e8d070343034180d7018d5057922b182f141001400a8daf46d92341c0d0c06a206b70342c3ffa205e121c865a4a3d17ff86cba60210d0c5bfa121c932b0cb504004487215210bb0865a4579215e10adc084f026d226c90aa205f105d722ebd0bc48d974343036c8995c10010bb08d2b46972341c0d0c06a206b70342c1b2e08174f6902bc90af0856e04279f10820027ebc3e421fc80fe907f011a569fcf1a5d040046d7a36c91a0e068606b70342c1b2e08174f691a328fdd07f011b5e8db2468381a181adc0d973f7f147a28671ed20fde22b2c579417613da47b4e0bb08d2b46972341c0d0c0d6e06cb87b4815e498aa056585e28200217610d8c8d8f468381a181a0c06ca035c07b4815e485784c55015b00bc48acb102f05d8432d230b8185e0618065f87da9158e1f9246c7234281aec0b862e411f8a444582e18121c8baa4b9022e6c2e5e1aea121c85484f8c21ae90d788d070687834ac1a6c0b8605d522ebd17360a9e0b7c849282b6015e13ca48d6e44258341c1af62c5e121c8d064685a341c0d0c06c6069702ebd175c8b8b297b04004fa807d88102e8d06468381ae8170c2c1a0ad80b863ebf084a162f0b0646bb234281ade7ce2121c86c646c72341c1a140d2b06bd835d8162e8b064227119c8f98a15b03e948d8f434301ae0f9c424393e761f3f457f824d80aec849246b722e6c1a0e0d7b0b15090e45d522e6c3e6e124a1a568d0706b7015882bb42439126c056202bb25c81231c35be0800890e440ba34191a168d07034301ae80d8c0d2e0f9122e6c0924893602b1172085c30baa84872196916f605be17550832034301ae05794646c324452ee158e649a121c865a45bd816f80fc40baa4cd71ed282f1217c44d9424390cb48491052d814b81dae0f1e03e083e381f2e0cba3dd31499167706e4481a1e308200215e115e4884f05650817824122419084c082f102f0c460cb699838352235291a1e0689034a035ccc7e417610d440d6e04db217c4579455342ec415210b200b670f6da15440ac41a2543632363d1a0e0686036501ae03da42bca0a909ecf433f0305c0aa899cc46b5a6024c10462a82f1479402ec41a481adc63f208008b8602b107abd3cba1eba4683835b80d8206c60368815d915e48baa456d83058168c081742cf22ced119c18ea0bb086ca0f5a01789182c1eb215e506080c6aa1ae10d0c0d8f3c4b05d84f472341c1a0c0d7e0365052643d3205e24304063551ade8d73468501a240d8406d206a501679167689b64283063a82ec2305815e48d6f46b9a34280d1206c206a502ced0be026da080085d846b701ae80d8206c602bb22bc917548bf3060b017890d988d9a468781a240d8006880a4c815b00b0c059e440ba20b82c0c77682ec415210aa8976e175f1e134f1014ae8487a327811ec0b73065921cf11cf68e7e46df01b881b940df2071701be0238c0484455ba11a4cae42e1859dc17611a0c8688468381a241adc0d9a0f2981789182c642a0c1060f609b498a60af10c16030405e2831d05a08487234191a168d07034301a481a5c79060800890642412231ca43c5184f1542419090488e602310492849d046e865b218f0195e0cce46278c0b8200a243d31b21481022d222cd346224ba0dbc86e146df01b880e6c0741290b13ab4ee289be86df13c58200a57885d942e18163c0b9617551e11196d0b9b17550bb2436f21b91343a8dbe06e501cd80e780e5e062da32cd196486012f4f0cb64f02a1cb11cb68dbe037101cd80e780741062da18b919668cb2466d11ac85d9277b91b7c0e7f0efd239ed0e7c86e206e3839bc1c744e0219668cb248e1077d52d90316e17648af74ef38af685d9232d919669de519650bb2471b01cf015ee8af64659a32c917d40c0717ad0c7b031e11dc85d9232d91934064e23c90fff02960295c0f0c95540f510bf202fd0a2b826407b48353235391a0e0d0a0683034ac1a4c62b21cb69dc0311906de4372236f81b940e5e278b042c104d06010c5508e6090505cc169f040145d921308130c51a21cb686e2037d18d986df037c8c6cc2fc82f142ec91cfe874146df01b880e6c0e5b08df062e823014878314822984f94342c1a8e0d9704db212e8ed4c18a44f7c5a1c2a44176133ae178a0dfc0e1b04c58510832d2703d33b61c150ec825dd50d448d4743522341c0d0c0d0f06d78363c0dac06564657231ac0cc28ce73a9104004487217613a88840a048b8751c3ac61d7446838359c0d940daf06dd81789348804da45fd0132817ee04c9032b236ad0d0c0d6b0e1fa2e6833b468b480bc15210bb0865a435101ad00da804da42aa2195914dc0bfa02f12365d0d0c0db20330a339cd0fc17610cb49d53468381a880da804da432b232b917f406740635817890cc28d9743430db282ec219691ace06ca02f12691009b484ca026482a1919d60b86175705d84363267186c7c10010bb0865a4e3222ae815760abe03aa01010101c0bbb0e46231ac0c701cd00e808746d3a520bab43632363d1a0e068606d7836ac0cc286740cad065a4675819851b5e86d84683834280d4406d406d3813690cac8a2705cb0c9682a4219693a140bab4e888195919ce06614a6c05b086d7c15210da88dab468381a1830848d6b2995090e42a421b190d928d070344834ac0d6c14ca0925090e42a42196909101cd60e6e2341c1a7e06a906d7861080cc28bab46c72363d0d928d0a034301a241a3e06c206938351c1b5606b602cf226d909b4865642aa2233d19cc0c8a04e301209099c84a209e50d1e036081b180b3c8bab4a5588cf8487215210cb4894b02a105a4c5d5c19690b88059c0e6501985395636be121c865a4e4c0195919ce067403220339819141cbe0249272ac695c72e409b48d4a4344835cc577c72b0136c86a243522341c1a1e0690034e034fc0d520dbb034a07274267472a51a0e0d6e15df0548434801a701a7e06a906dd813393932055446b5a1a181a4e0906023b0725513bc129a138c72460dac8d0f06b90aef832d2133939208ce6044f84f28cd0019d908ec09df094d090e42a421969195c86d446d5236ad0dac8dae4683834280d0c0d0f0344834ac1a7e06a906d78347c0d840d6b0352034a8167689b6426d21710170e097202492198533cc854202412155108e404a204e3013390c4c13ca121c85d84e1926910318c09b6426d268fd12e60bfb05fd01328099209960244812300cac86d446d5a1b591b5c8d0703430343c0d12069006b3836bc1ad60d8f06b9034a838701c3f45c302ead172e70ea0a90865a4330a2a1814dc155211dc04823321065a46358198538660b9a17570b3615df04004487217610cb499e302f1213690d948d9646cba341c1a140686036a01a800d540db2032b232b918d60661433a0339819141a16422081108101404f2099d05d842f0017841d7c0ef305dd1a168da08702d1d7c0ef3365904004487215210bb0865a4df021028116e08ba045d82018371686d446d521b591a0e0d0a068781b281b5e0dbb034f0356c0d8406a406b9026d909b49b8c059fa2cf90be20b8702f1225f90cc28bfb05fd02fdc0a10857842a48174833b41001121c85d8432d26e250810044104430100810140489024606e2d0da88daa46d5a1b591b5c8d07068501a181a1e0689069f8359c1af60d7e0365036bc1a3e069e035901b081ad60d8f0352035c81a5409b6426d26e3037508b870330a6ec117f60bf70d430b1b82a4217610bc48977029c015510a820a7f099d05d845d5a6e740bc4897702f881681167688cf4593a2d1c241415210bb0865a45d9813280992097e4dc8233ac172e05544a4c8282c59f415210cb48661454316ae863717ae8657231b8d714176136061b80468381a880da804da432b22fe8d35c19691a0c0d2b06bf01b281b5e1b5e0dbb032b93686623e08008daa46d5a1b591a140686068781b081b1e06a405d5a26d909b49b66040ba2658d2b410010cb4882f0419016790b408b27463591978200224390a9085d8432d21710170e04924330a150836868daa46d5a1b591a140686068781ac81ad606a402aa226d909b4853844bb825d8339a178a0cac8c8734d70548432d23cdc2eea86a246a32351d0d488d07068501a181a1e0daf0359035ac1b1e06d6032b232b918d606383587040042ec26c0c357a8bba0d22026d909b48bfa04cb02fdc0cac86d446d5236ad1a0e0d0a0343034181a560d7e06d781b081b1e08174417820c836160bab42cf21681164e8c6b3335090e42a421710170e190c0249251490a84669a0800890e42a4217610cb48aba055f01f6008080bb60d7121b511b548dab436b2341c1a1406860687834ac1b5e069e0361035ac0d4809b644bf218e0167e8b3b44998282c170e69620a90865a432b232b918d606380d67825f8136c86a246a32351d1a0e0d0a0343036bc0d640d6b06c79ac382a4219691a76869e469f2341c1a14068606d7835a81b1c0d660330a19d019ce055445d5a171029c410010bb09aaa0d35a1b510dac8d070687834180d9406a406b901789136c84da42f8812f015de884f102f04004487217610cb48c5f0318818c80bb419104cf181b511b548dab436b226d909b48d07068501a181a1e0d06069581a700d3c0d5b0361035ac1b1e0d720d3ba171009249a85040ba6a09109e05d20af104004417820c859fc10010a90897e440ba212c109e04260577a1299166e05490a11040044872152117568b3e459da106012fc846605058124912961552121c854842ec21969195c9a524637031ac0c7005c402f121b291b2e8d07034301ac40d680d2e06d91799824925e58330c2e1834a48b1e313b0498119f05d8432d21959195c8c6e0635817890d948d97468381a180d8c0db209f08bab8352268ed1a1e0c6b036b0cae82ec2136933ae8bfa3055065a435121a911a0e0d0f06d781b580cc28c870cad056c0af1044a0228882682c80158897c439fd0e828dbe0371037ac0dc217df087090a085c3016405d7c243d1be4106e31e917642fbf0b1f175d08d6104d06de4372236f81b940736072f0414831741001121c854842ec2196933c609b6426d225cc33de8d07035a01b180da81910032b232b90bc48c6b06cb2365d1b348d0a034301a241a740d2e06d901a200cc28817433a0339c084c084b02aa22ead094c0937092505d843650178932208dab43430363c170c0b1e175f0b3b459fa1710467c17610d4486a446838343c0d9406d60c8805e28637012e8195c9955136d19d0080106a243522341c1a1e0d06069598cd84db2136912e60996102f05d847c703e5c298e86b446b5a341c0d0c06ca06a3836ac0bc499b809b5090e432d22dec0b7c0bab4637065bc6c7c2fe832b424390bb0865a45bd816f80fc40fcb05d5a1789315a1b1a0802890f4459222cd112e04292f210462120d065a46d7836ec0cec198617d6262e0d0c342e080085d8455d82af80f8207d123370b9728a50d0643422341c1a140692034898a385450cce8bbf062a47ab41b511b548d070685035f81a3e06c20c8f0233c59f410051074083b143f10331b2f04014226016440c5c8e6e4737a39c90dc006e206e501c240dd006f20c70a22c908b484c40214087e873f8cce8cae0a0a8343036ac6574243d196c844c02c8818b90e6c8e6e46df01b801be407200c6ca17000b822c2a156e89e709c30434102f0544125d0cb6438b039b8156e867a0c59067a156f12b20d4908b24739237283794411d30c806e2072d904f82c881130585439fd0e828dbe0371038180dc2649e08f028de14348ab745450a0a839b239bd1b7c06e2036f037c81bdc17e129470bb24703839b813748c060c591740137d072c472f236f81b940e0603721927870da1c391b7c06e0036f0381c302c26fa0bb0865a4617018602c142439172c0b9b0c6b143f82ec219690c622c9e121c89064241211800944124a080098e60c73848285d7a64305d742cdc5d7c17610cb48c5f03180cab82e202e1cc2142b1857941cd91cdc8e6f46df01b800dc40e170387039ec0a1c865843270a0a8c7d015e131d62bca1adc86b8468381a181a560d8f31bb0e17070f028e9147685260a0908e6092505d847d583ecc2f141001120c8482420c0213840bc34191a168d070343034b8c6fc1130188c276a0d2406c60c4f0baf838301c2809c027ca121e895f0258892e82300492820021640c12437790de28dbe06e3839fc1c5e62ca0d285ed6314810061a0e0692120d0706038517028c618152109f809722e0306a243522341c1a1e0d06069581a50c564152114d40b8b0445849c8497233390c980b9e19ef04004c510548880b8ab78497222984abc1b19309a8d070d9509064bc38482858f985582a42292c14943bfa1a9486891ae7042a09a908ee090504da44d9a20bc09f825fa28622eba0da898541b57065a45c302ebd0d8c8d8f468381a181b5e0dab032b232b9190e0c6b0cc3090b4a8d106e8200a1cb11cbc8dbe06e5037781c0c06e4022d222cd09bc9482137d0e0643822382d1b7c06e206e501bb01be40e33073f81bc01c5c0e3b080b8116911668c5b43172423420b841aa19160b96056f05a68396239791b7c0dca2ab30b960b4d10d6215906de4370a1b911b7c06e206e501cd80e820e5e209f0b8a26071855435c21a181b1e605215ae15e21a0e068606c782ebd175c8b8b05c518428200217610d8c8d8f468381a181a0c06b8304f065a47ff83398627424390cb48d2b06d7932982b10af2856d0578832d235b90d708d070343036bc1b1e0baf45d722e288cbc2ebd28042eba2fec196a080085d842b7017f0102e865646832341c36a460800bc48c0e02bc22bc90adc0ac7102f0ac603048af2856317fb83962396d1b7c06e2071581be8238c2ade0802886e2fcf0b86175f0e7f4743236f81b940deb06fb04718242415211eee8a4b1dff06860d71090e432d21b291b2e8d07034301b181a5c0db205d7a2eb917160b8a26530548432d219f80c120af246b721ae11ae48d0703430343c1b5e0d8f036b02ebd175c865645c513e182db02dac3c4410e841345e7c70f45e682a4417611b5e97dc1b650401443b975a8200a10d88edc223c583c341c0d0c06a206cb81789182c5e460a5832ce196c852c234d0bb2473fa1d051b7c06e2039b0396c20aa316e2dc8405e0a980a9e0553051e92dac0daf436d2341c0d120692034c17b5836325ee86c7c1cf00e820e5e2f5f0d070343034181a560d27020022439120c848242310231cbc1c295ca2f418e04bf41cb11cb68dbe037101cf00e825c9217cc2f5a175e8bae45cd94968b738d278487234ac2f045b721b7c1cf20a90977b077f229183d0414d04e5c12490cc2853802a1055482d0a29cc2e4c2e7849745cb8351425dc4db4255c497424390a90865a42c021609126c0b8a0b798492820022439118c0461040ba11c424943a3d16dc1d8a2e9a333a2ee41522150e0a8b2ef1054842910149077fc24b9141408da0a1d040042ec212d0bb6429280a481e220d0c36ae0aa886c9434486b682002176112ce09af0f1306e00e810cce45eb257803a0c36f836f4243d196c853c0337024b90b4288f2039225530242410e0413432d91be40e7f08e305291199c8dee42a301b881c5c2ade299239ba0c3c2c1e125c8e8646e50df68ba0100b82432242d08d44bea0dbc86e146df01b881bd606fa29490e064705251d91b7c0dc7025801b781be40def2e190e17070f0141028d45cc06f5c3228330c1b8070fc36f8703436f870f412491a0e34ae0f3c8b6e1df70fcf45b70f0787db22db83c141005107e04200a210cb64659a32c90c7847020bb0865a4617018602c0438d91c748dbe06e381b781be40def08e3170c836f21b851b7c06e206f581be8238c242e2a8217220802890f4485a121911e4047a0497211a041341cf123b4530a09c027ba0bb089b642fd09af86d9147a852b826f9238494e71c1508cb09390650199d14bc1b1f0d0706d7947a825321508330c205d1a0c8d0b468381a180d8c0db20a3d154f8487a253809502ade24522ebe28f42ebe0be8286e0dc41d060e78873e46df0371c0dbc072c0705149f8487234ac0d38155609250c4742fa09be82a4234191a168d07034301ad01b645a06176486fe070301cd8137c862c42fa098e8a430e6f825905b110ec257622d808eba2c550554468386b48200a243d2be8888702220206c124e16970b5304fb8121696aa08f1239ed0dc406f02d5b081746838d06853585548b55a1404457c5a0074d439fd2a2a8dbe039e11ec865b21cb11cb48e5b46df01b800dc40deb039e037a80e82090b4659a32c9238211fa0a2205022c210629062789aa8330a4b50363415210a128d5a46ada341c1a140daf06b5168186238313c31641a891a8e8d070343036bc1ad6147a0aa90401465b23ffc2cd407ee03af03e580fd404b20afa233f80d000cce473fa1d051d0c8dbe0371037281bd606e106fb14b78200a243d0d0416590b152221c08880eba03b0812c80a0408af46ef21bc11b7c06e2039614fc8200a243d0a908bb2465b214c00a620532053301f241f36049406638539809640502055ba38ad1c5c8dbe037101bd00e14072c073b837b81cf6152208f60242d196487bc465323e2908e0047e4643018100b62085604f702e5815ac0f6642d4a13200a7c465a2bb015090659212c817648cb64afa230cc0c340bcb0663014082c02862c428881cd91cde8dbe0371037c81cee0dee0a518ca6839624f091b7c4ec60802890f4443811101d74076103a8212c8115e8dde4378236f80dc4072c073d952285d9232d92bb015f54619818681efc862c4259039bd2be686e21bdd04b209ed94b48487a242d090c88f3023c011a8281824ba08028bb246f5a37bd1b7c0dc7036f03828275689be426881348a3f41b8872dc21e83c2421e83d2421e83c5421e874d421e83b443d5910f41e2217648cb6463303c3d2a1232ce130c2f5a0800890e42a4217610cb48d06069581a701a7e06a906bd81b281b4c0daf06dd856011b1c86c9468501a241a660d4e06bb036dc0d6c158f0ad1812490a6c049c4ad201985173405410313019d90aa88b1a44f3217f0109e051202f12266d102e8c3a2acf0c3b28f9040042a4217610cb48b9b02a0055592b2406614537030ec09cc8b074419017c4102e884e2a8705d843130560c33b424390bb0865a45c502e2c299a142c0330a12490c4c06764aab22c6913cc8b4b2ab7154f448721969170c05d645cd82e68092486614a6c030ec2ad68d0f035e02c1d16660b32024e219b11a6e86891b750d36036e0530024e41a1834d4100112e604e646a7a1aa11a1e0689069b035e809388418160f0d0a1a4d051405fd864a870301b90a33419a0583c2e6c2534209c40bc100108600866102f0622053b84ec85d722e6caa2c1828a6cc1b8037b42eb92a8686c643130341c1af62c6a175e9418175d153f0cb506e21c5d0bb245e3153d8a9904fdca9d432d90cc40c3e29d905d84a99051e80bac86c64683835ec0d9454ae0bb086d846d9234280d0c06be06cb852d458d432d90ba20662029e01740156e85ae423e0a8f85d9232c92a1632ce0b681f86196c91c2031621888a2d41005090c890b4234023cc41342ec91cfe874046df01b800e780dea0659232cd08fc8c7a03270bd68200a1cf11cfc8dbe06e501b781be406f808e314b78200a243d08bc08be12150e7f073d91e286f9237d91b7c0dca039e03a1890ac2ec915ee8af642b802b7c26f40bd645f3862e8315062c86f9250311b7c047a23930dc70e7d05484292029280a44078147cf23db90c7c046c0659a14391cf486e00e1d0c0f0bc5090e42a4219690a6c0a6e27f708f603280242d19ee8deb46df0e8a82a4215000a824ffe0a6c15520dc007440ce3090e42a42196914b6052e0aa90e7e48f8120882cd066c85b5016d03c442e6c24941a18693c17610cb48c2f030c058c89f0140584f32312c2f14505c27dc14af0803049c4465881789fb14058200a21d810de209a121c865a44a38173809048661496a069288e304f808ec42fac5eb42439291a196a2756946c137d0bdf0c3d0c9f06278cf78537866c820021761157c2c9e170e090e432d217100924869845cd01a240db41986170e05c427f70dbe0371039fc1cde521611ce205e0dc41c720c5c90e518b705f617ad083b28ff04b1044b845a842b882685eb2261c41342c1d167419b20a90865a467d033ec330c243d1c0c8e0a46df0371c1be40def08e3024b911e4242e08028bb242608130017ac89a6104d040149d5a26f909a204c2104d0401421e021c8413432d91966934908d2862c88d18cce82ec23ffc0d7006ce02bc215d917b618320bb0865a42ee02ee8330c10010bb08aba03aa01db80fa807d82849142628770d6e46b92341c1a1e0d2b034a143184b90a0f82a421201120c852011dd057646b721ae11a0e06860695836bc1b1e0baf4a160bae8487224190904893304a3849284872196917360b9a024921718330c15212842196a0a90865a4a0ca33e819f6066146d7a341c1adc15da0c200c1a17ad13370aed0b9a27ff06de4370a36f80dc4073c03a091e2872da4f6d0dc406fa238d0c470c59040146f921be91b7c06e206f581b84090c88d7104d0dbe1be505cc05cb93ff82808f4784872196917160b8a0249219850d3086890db50b8a0cc313ee0485a4f8111de0df248de836f80e78478a1bd686f846df037281cfe0e7e23c50bb2428084ead137c8c5b44c393b283348339c330c243d12168486447791b686838d878200a243d0e588e5b472f236f80dc40dca06f581be80dc8090b4243211a811ae092e44778826859584cdc0aec885f27550cdf14f50bb2470301cd89dbc10050e588e5e46df037281bd60e06037201219137c883e104d062e462da4ead137c85f406030bd68200a37ac1c0c090b442d13ab8281118d828084de89d383e7d09644c8e274093274695a341c0d8c0b8605cb05d48487215210cb48fff05cb04db9175c86c64364a341c0d1206900695835ec1b0e06d006d781ad8162c8b4e42d32128819cc08eb424921985189c853e0513029bc09dc15520cd0187a15ec8af7462da18b90c040be717ad0401439b239bd1b7c06e2036f037c81bdc071c057ba2099238c4d2e172c134a48368bae82a42196919f40cfb033f019851f6c8daf436c2341c1a140d6e036081b1026a28e7e46e501be026ae885f0aed090b4243211c0117e0b4e45d3059e8659a32c90c680c86059da2e982d3420fc24342e582c541b790dc286e446df01b881b94073c03a0839788e141b790dc286e446df01b881b94073c03a08397890ac24390cb48d6e435c2341c0d0c0d2b06d78363c264e0baf45d721710170e049242e7066184872152112b4095b09251302423d0242d1bd68dee437c236f80dc40dca0391039280e580e7f0737839f80b28121507db24b4d196c8624096683339199e130746838345c1adc48720cb48d7b06d781629173419860a9091ff09040484c242a0fb6433f04be497a423c8497414088e442e18175e858048c70d8e8200a48a11bd686f646f7236f80dc006e2036f037c81c2e0e1e0713838cc0e440e4a072b039a81cee06e6037e01c380e540e67039d01d101c5c0e6f041321650255212ce25a70d071b5f1237461b82e180b00921f1aed12ca465b219e019e62d6a196c8cce428102ec925628aaa029d04aac1ede850405ada18e00c020652495c018a90a34899e1e8f054845250305c15d68cae46b92343c36b4243d0ba20ab74955816b112ac1742176486020ae5090f42a4232d908e008f6047903de91414092e4290824bc08d0126c0667214f0250092830949a336c089012820d848d0a1b1d090e42a4214380ce28f6f42e1018e0167686c143612341c1a140d2b06c70124912b42ebe18ae105c05478ab7893c014381ede8638091ba30dc170c116216770cb6431a033680c58850107a3a305c170c0aeb459da35bd1a141b0a17648cb64331049910c80864145f5829cc50d42ec924ba123e092482f59189e050218b7054845d9232d9190c0c9f033c02f59246c062c427f014041ece8f47429f01320182e0a2e4575a35791a0e35ba176485d1091f02f59189e123742c8811200b900c47453b04a085d9232d9178c1236091ba33cc0ae42d5e0a0418b217648c3705f3817d008428a1e044503dbd170c0582431c0458459dc1ae10d0c363e121684864479022fc24320f6f431c02cfd0d848d0a0346035bc0aec8aeb460b886b8200a243d11ac046923a30bb248f40cb68200a243d1cfe87414743236f80dc40dca06f581b841bec47d20802890f439e239f91b7c0dca036f037c80df047d20802890f43962396d1cbc8dbe0371037281bd606fa03720242d090c8826447911c386e5011e8835c2a38173c255e17648cb34659231e88dfc32cd1964864c064d8333918ec2f5a17648cb64659a32c918ee0c7a08cf8cce8439882686df037c88e341005121e890b4243223c808d408d70497220990df486e20dc30e7f48dea36f811e40deb121704b202c9118d8487a2578096024ba08d024ba235c32da18ee064c199d0c9b17ad0c3f17ad090f473fa3a191b7c0dca06f5837d88cf411a84974243d0e6c8e6f46df01b881be40dee233d0cb248d5819e066742ec919668cb2463b018045eb432cd23460cda199d0bb24659a32c917cc0c9717ad092e4235048685c58492832d2361c1b5e05a645cb866186c5a28b90d121ac2231e361e1a1406c20b3d05c40b3d0d070d8d0d0a1aed118343962396d1b7c06e2039b018b918b68c37031210778200a44f0214010ac0827818b918b68c3703120439420b80f67458f0457d1bbc8ddf4378236f80dc006e2036f0385c0e1c0dee04132450c22b6090b4483a2d7c117e0b8602cf216011b0c86861aef08b3422d2226c111441c6121e8bb2465b237791bbe86f146df01b801b8e0df203890399c1c5e092e423c012a014140ab7466f829e9188e898a046b02f9850f424bc21ce090e4695835ec0924889f162f040144872243d21ac062e462da30dc0c48107743710373c1bdc0704038601c401c8c10e1082e03d9d163c110f442b023cc08f408ef0459a3de91f3e8dde486782e581b7c0fef02c5237c81fdc06be449721fd81a14092f07f581a580fe2889f09250bb24483a43a811668dde4378a36f81b8e0df206fd0389c1cd40e2f087ba43f1151c062a43010301842f432d9156e8957466f833cc6674243d17648cb644972127808d20ab74282019e80c548a8f43008301828e4226c162e8d7b468381ae886842ec9196c8c3f031090498200a243d1cfe8e8646df037281bbc0df60459a116910ac422e08028e7248432372810ac06f211670b860b01040142e88215808f408ef042d0216c11668f9f4595013781fcc8dde45cb01fd11e8e8dbe026401c781cac07f242be02e7c0ff08fe747f523fc91ffc0ff343ff01fe91ff60ff647fd01ff07fbc1005121e87364737a39c91b7c06e206e501b781be40dee037910948200a243d1cfe87414743236f80dc40dca06ef037ac0dc20df60459a1169104c883a02240241d129e24ba121e88f302288241d127624ba0c5c905c18b7090f439b239bd1ce48dbe0371037281be40dee03790241d1166845a449d8114449741bc01166845a444d82228163c0582458ba41b035d411e049741b191a0e35ee0df0242e196c9063462783339114e8cdf02a20ab785d922f5917ce0af742bd22dc85734188466742ec9196c8628031482f59187c333a0892209a0c502f5a0a9089f720770bb243088306c5eb42ec9196c862e462da18800c440bd646278cce8487a1bc00df40e2e0737822cd08b4862e444b013a4125c84a9156f0548429f0132027841005176484c00260900386e50e5e83430d2e85bd03f1880bc243d196c8e064703a1c111b7c06e00371037c80e140e7f038481bc01c5c1014080b82add15160546049723339112c06220457a279c276432d919fe0681199d090f465b229d814ee0aaa049723339114c062913e7040145d9226f909bc84c002608267c09a00bd64413239791b941b92

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16991 21086 == pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16991 21086 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [23, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 3 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scCapC 16 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b48 : f 48 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 77, 79, 85, 97, 145, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b38 b39 b42 b48 b72 b96 b103
