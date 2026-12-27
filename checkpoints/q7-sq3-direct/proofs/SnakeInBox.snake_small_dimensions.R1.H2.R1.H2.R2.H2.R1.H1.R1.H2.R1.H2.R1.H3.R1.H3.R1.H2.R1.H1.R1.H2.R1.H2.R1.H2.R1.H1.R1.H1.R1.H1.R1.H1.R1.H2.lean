import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 79791760605864921497911300))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 8247209713667) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 25840603750407))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114910844559497)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 31337759301653)))) (.fork (.fork (leaf 31337759301641) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119309428007063) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 97318121824393))) (.fork (leaf 101716168319113) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299827) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259986953))) (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533))))) (.fork (.fork (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1712209))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 140244250453817950360633488) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 64327135158341))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206611) (.fork (leaf 119311307415701) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847))) (.fork (leaf 47834326425623) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129856716849) (leaf 62129722695761))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329169461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615723) (.fork (leaf 8523833451) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4227341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4342047) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13423108168)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033720928) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))) (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3be80800892747ff9728d080c08ce024b038c81d240ea2075383adc1d748ebe03b1162f509e809ea04f5813d80e988e96439b3710412f40eab6a6d22c18169e0b4ab7bb07bc2dc8216801df60e5303ac03ffcb8ea8e5a03e703e781fd48feb03fb03fb81fde5908427a027a809ec0a7a053b03cdd1e3e8e8644bd171e81e9e8a332e3e03ecd65e487f8465702d580b502742076fb2c5e40d42c1810ff70b2b8ee0fb345a987f8a587156783fc43ffcb8b88a96072501f411f4607d203ea03ea8b17a84f6053b01cf9b8ba0f92597921f5927908b5605a5816a01dae8f9b64f907cc85a987d685c5a3ffc0fd05c4c45cb818601f1607fa6c5ea13d013d409eb03cf371040fb88b530ffd126543e5170f91c8c0e662c5ea13d013d409eb071db71010ac92c4e1c9c8b531cd50c6a6e10214800a420f8603e3162f509e804f6053d029d81cf4897a2e1081da9b85407ba45a98f8fab2395174b3dc159075e6cb0e07c7a2f880f448cae028e15f182a542d587c7c607cb7e485642dc9232b8169605a82e0883b981dc458bd6d60813d013d41901a47709b3028e03f3cb7fc5c042c43356d509e809ea09e4334741e6cc9f20f350fe747ef327c827905799427b39b582e3231a914ec0a772c5eb5e65186e061c061d83f9d1fbc947e793b5bef2c5eb52547dd413d013d404f6053d014d814e40a7607d7a2d4c169e0b4a2dec945f81dcc0ecf4767239bd160c087f10898fe3866936f4e1d1c897a0583021fc1ff40ffeb76d040142e336f11656604c804c9151d95ae0081e45d3a355c0ac006e6037502adc56f410050b8cb2b32a3b2355c1b3406e803750138109ac09ab05d3a2079155e5d2e171685c64b9ba3cfd1e4e87f469bb2cacc7f1c55f2447f951d966920a3306ab83d5d1b340470024723339199e86580659832bc0cf80692067b16e54173485d4031002e9d654551a60bc40c532a86d46887ff14cd2c5ed6bb80fd00fff2dc021d700f0407ce07f523fb8b210db4e027a013d81dbed17e051bd48c877d81d601ffe5b4307f901fe81fec0e5e03e083e7c0fa05b4e03b836d541d0e89772852228e8087c04fa285616d89150c0a8b285911115124c849246ab86c2aa23c100538b89cd40e078355c124c8492435b11bd8a88684b002411229d29d43ffc09ec57996da6a17d0a900d63e0fb5048ab5850fff2da4152010fb4db3cac7d0564057f84f64773889ef96275b282d9616cf51f4e0e7b427b58bd87e9db3b82205ac2ac5ea13d013d409eb027b029e814ec0e8b039f039e8b65a84bc2d8c158f473f56b68737c399c0e680e2f427b58ee8200a117012f45b16440d0222811160e67039a16c6509140e6b68e186404195d5432b5b41c6a0ac82294b5e109b3027d16c411ee407d407d55679ad6196c110f700fa607d3962f513d40f2e478b36b10962052ef0fd50c6a6d7f214800a4207c629c007ea914a03f4cb17a89ea053d029d8b5ea879e658887dcad7801e610fd4878c6588508aa99a232ba845410011ffe080a022101c601c6c0e460725039680e5c87300733162f509e809ea027b038ed1c5cdac326050e4e87ff96b09152c0e4b03aa03bd80f7007ce07cfa3e881f4e58b9427a027a809ec0f2e478b239ed12f45ac4258814bc83f5414707d5c1592a6d48a52d5fc27ac0be95e66b3b484f404f5027ac09ec0a7a053b03bec0b8c8c6a47ff9693117440bf602ff02ff80c000c7f03200398c0ec005ce05cf83fcd1d148f3b4791a951512f40d5706ab036680e0843b34b6a82f88b50a0fb7458305e342cf68d6a46b5a35480d540d7e036a0368cb5148a8605458278d137413a2b4ea17a044f3214a0205245d2183c05641974217e9168c0cae03f9369d4b4bada6706a905e340b8897a046bf02ded3a0429fc0a6432bc2d29235481ad40da22a30813a1127e89ba06bfa65b50d5436aab4ba8d5206bf01b5013cc89e3423081168137427409675040146b5036880dc2054a6d2a82749a8c426fa080284c804e7254686bf01b50127e996d4227026ea59d43ffcb48c875c07f523a1912f552321ffe59e52d1b83fd81cbc0ebb03e081f401d0e879c6d1d21592588c3ffca900887f0fb504016d012103811a6046a046b0127012740ec7074d23a5d1cdc897a2d14153683ab415901d948cae2d0503ad9b43832e845a383acd4a128d5724f9d47285f10309c2790d5cf23a701a491a4e8d2a474fb62f80cb00cb6065d03acd199c0cd6032e02d1e99c42d18664ecb0e05f104f210e9cc9f22c610eb38729967ed1ee40faa039f21f59195d49d618d4d9ee42b201fa9195c59f14290014840f8c543f1cf559ef03a355ab87e9d2f2acf383ee80f740e7e43f5225e8195d4272a8e8d4baa7590fff073103afc1f0c0fa303fe03fc91e7487445fbf92c447db43becb3aa0fcf2bcca2f8acea41fdac8441d600fd00c6a47ff81fa9b3268652054302a2c15240cae0655819501fec0e5e03e081f400c828e1f47112388d1aa40d5706ad0365c0db00d560381166590ac813c845f3017d00d248d264693a34a90cb00cb3065b032e89a3a0cff06770335819d4065c03ce248302412599d1e2ca5b541d0e8affb1db0fff0517028ac886007a847b335e7a2cfc3ffca900a78d0fb5595a457d81d600fd0590807e7810051ffe579945f103098b300881a024f039790e6854736b1e017d2c6943ffcb2c80ff603e081f40b21a8564057f84f2117cc05f4056783a1d0d248d264693a34a90cb00cb3065b032e8199c0cff06770335819d4065c0906593582e3231a9b17a85d2063f0beed1c368d5729c08e4f2c7e41fa0b2100fd303ac03ffcb2120ff2072f01f040fa0579945f1164350ac813c845f3017d00d248d264693a34a90cb00cb3065b032e8199c0cff06770335819d406a2032e04830264a12092c9a9640c743c3ffc09f44d1d03ce364549e780fe26c8e83d99a6708b4703f6282fd82308d57038621c391c440d5206ad0fd040e000d9b0b6abc599992031782daa0c66438621c391aa40d5a78b70fff0517028ac0f508f66599205b548b4ad3761ffe07da6a4b228aec664394ec5ec3ffc1cb6075c07f523fbec5ec3ffcb1fa8726075501f411f5562ea1fa763eeac743eeab1b2856407e795e6527b405f419d481d601ffe58ee072f01f04960aee721ca762ea080089276bcca4f21760813da0349234991a4e86580659832d8197e0cc606670198819ac08be445fb4bb1f06c3ffc0eb058d02c69162e41fe454960fb50e622a4b0e4f851596331b1748e62b18d0fff072f01f04a9008f66632b07daac5d2393da8e8d455a36f1af94625836c95c66319e4e8751ca0fcc0efa07e9039481f9e0f7a2beaa15901d5e588803e515e65279085f403492349d1a549901032c032d819740cc6066b01970b13487d6476ba32b816ac52ef025e01cf9a1388aff09ed33aa83f5232b8b12a8afb24f05414ac459623509780b562850a27bc13e43b77b1150e6f49ed5510a4f052ef8737a2d5a8c2c12280f94579945f104f210be80be605f181a491a4c8d2746952196019660cb6065d033381a1406a40331019b819c60cee068f0348c1a7e0cd6067501a880cb8120c0992848241f2c07ea4657161489e78585f6bec01472bf041001124e8490448faa20ca66c20f12bec160c1a5de8b4b02d40aaf07eb4289c14d605380517028acafb057e02bfb360b01cec8e776c1ea150815140548083d249ec0d808d57038115e799545547113ac0e734635227c88de6bde444e38298c1aae32f047110437c930c1d09169650a32bb5541484bd14bbd09f40b4b268e9606c1ec68f4e636311c791aae06c00384038880e2c57a06bdd8c6aac052245c11fc08fb1b4b04e0109405442079521e518d8c471e46ab81b000e100e22038b555282002249d3f1c88df023702039125c8abb2c00222ac799c18d16dee0c73462b05be10b140b12058b02b4d1846191a18d4d2c72bf334bbd09f405a8268e81e991ec4d7c6238f2355c0d800708071101c5abde439d90e8285a806258d17915f746ba0b400ace05a382d18a828d2ef296390ec43a142bfc27b451b0aee557c8475383aad0ec88cae05a981470a8e8a78d46ab27e841aae06c0a2d90f962bcd0faf8370a37191b8e8d5206ab835680d50070006cd05b562cfd5e8114c60641462395eb510dc16d54354235481b2e070c0631a14380c5c32e6137f05c662d28318d0a1c062e050d8287809c48d9746a901b680e0012d562e3054a4527555282e32f8f9aa7c89af7c8307caae1b0e532bb581d601df407e80932a1f981d5e576f072915dc10ac807ea465703f4cab6a8f7a2bbb01cf8aefc0e6f68bf028e8a82e8afb23a712c19caa42d18168e07426bbc81472bb8c2bec0a3852c7875d0aff09ed03e5867524c0a1e6709b3a8290fd3ab8f05a0072915da50ac9584e08b95da215f70ec6a92b571a08008fff2ba8a202c119c0ea2075383adc1d748ebe03b115d501d568b062b2495b411d1e8a2f03b222d4ea39c15908768d64b0ec9040147ff95ca9081c08d302350235c1274093b074983aed0ec00ec704bd15cad0ac846d8476521680195c573a03a4228ea8c242d18168e0eb64759b5ccd15f6051c8e9d05c66a392355c1bce0deb03810386c0a38ff16a9b81d5a0fd00c6a47ff95c3116b40b5b072d01e041f3c0fea47f7825e8ae1c8564236c21fe10b400cae05c3237e90dfc8d5206ab81aa00e000d9a070d81471fd343ecda99a1faaadd056d0451383be824ca897a072915be0ab8cd61342d0153d018d4d6fb4290014840f8d4fe20fd48cae07e9d16f82b203e58ade887c6ac8b56344517028acac7407b647aba3ff809f4087f2b20156fc88c756f615f60e522b51a289c1df4126544bd02c180b0456d16b09a1680a9e856d943e3550b83f5232b8ada888c72b44d09eab6903f1e93ac13eaa48553b07d755b381df55b2a08008404072301cc2b48d5b191d4e0f7203e95691ab3a15b0d1d7d59ce18d48fff2b51b58a10c800ff347fda25e8195c56a4427d01470ad4a8b4605a381fc91fb6d30c03f1215f8a92496d54354235591aa40d5706fd01b00171492fa0b892fbd1dc755ec1f6f56682b3983bec18d48fff2b48a14800a42077803dc03dc80f8287c607c7b58a112f40cae02d02fb08932a25e8ad148a9603bd03ea8acd61f5a1fa75a1e0a3856092dab0e5205c5b59f10b980fab465714bbd0b400b5605a98be0076b559e01df455972a7687ea82b2159d5ac861e1aab8e85a0ac51040047ff8202c080c0ea2075d21d880ec8d628465701682977c2bec1ca40efb07ff959690ef007b807b901f050f8c5628458301680aa161eea24ca897a058303be8aca807caac5105a02b2823e9ca9da3eae0fd48cae2a7a03f4ca2de3ebe195c05a0a2e905aa043f547486b534e74bdb41ee0a99a3e3e0a38056405a9d4968549156fc80343ffe85a41102a3a4289c145f50520b8c8cae05a9958a50ba455f45f7705c643f5232b816a6562942e90beed1dccd474438624094fa7c3e5aa66d582d0ac8561103ac01001124e8fff2b09a233c08d00ea2075b83ae91d7c076221da31b60aa4e4a031c60a12f0747c49951fa756d608008fff020201c600e5c8e66ab5b0e5204d9d608a8b5afbb87578171918d48fff077d95719abc285d2061b8187018f6063e076383fd91ffc8bf3028e032b816a60c636a3a30f2438654e894226178b0bc68355ca9294d8218d48fff032003fcd1ff68e8a465702d4c0a38097a027d531583f401d601f2c55d30c80957611ffe0fea6a6687f883f523ffca92cd49805a9877083f523ffc1f9c8b53a8312538436d236d91aa406aa038601c040e20cc6a1f2d51061ffe07da47c903edc1f66075607dd55b487113516c711d0edd228c43b746ab81ad81b8c0df206fbc6beaad68fafaa203565daa628afb216821608a9d43eba8db055a80e8104f404f5130288efc13d815fe0e5208ee83becab320f9603f403de80fcd567616ac3b7e0fd48f33428e027be68ec21a870d6f10608008927431a21680aac4872203a801f081254092b063783dcd8db0073c47c7213d815fe0b4b02d402d586bbe8f7e47bda3b4d15cc16020b10812e0086813cd46852342d0d0c8d0e432c032cc196c0cb7065781a381a440d3e068d81a401a6406640669136650a780a2b0a1d0203911bf54deaaa684f404f5027ac09ec55582aad01eeaaabccc9c1cf5555e876a3e4a71800e7e439d239ca589d54c07d7c171918d48c1e049fa29880a948a4f0320a16f818b40ca3460da2e6c17a60bdb08848318d0a020a061f2a8a228200a35580e0432a8440f24194135cf8f208008b8b4617a22fd082419f98883132f0fd5552a472f954ad08b80aff6e9133270e8946d82a938394aa9141001124e88cf02341307d7c343becaa2807ea45ab15469aa1c1d020e749fd393e10e6f48ee82d580ed40ecf699a8ece83eb21cf916ac550e1daf0ecf44f7cb11825c526184cd1735821f253a8635354110a40052107c7a39e9195d50fe0fd48cae2a7ea2d1ca58e051c28d951cda8bf153e8a5de39be14743b7629778e5518e9c16e37f510726075503dc81f3c0faa03eb21cf9195d4bbe1f2c0eaf2a5c953651276076003ab353780e9085aa2a3a2215c10fc38931cdd440807373536916a63b2a10ff51d20fd487e82a68224f81c9ed4c345a9951d188114596a9988fef07d9a2d4ea20d5314a8f4543e6a3a23ee910ae3893a97505a005a9b5dd849f0398c0e68071a42d5151ad10ae087e1c498e2f843f8746829e152a81d940e6b07fd81fe01ffc0fbb47c7952690b400b4a140925cdda6bc1fd2a944893b03b001d5916a65474442b8e24e1e143ebd16a6549a449f0398c0e685474428e516aaa3d151f29974159016ae516aa8e90b530fd50cae07ff10068932a1fa0a9148fef2a20b2c500ff08cae4ab15474658a031a9a9068520029081f1a9fcc1fa91fa60caea1430fff07f983fd81fd551ae0fec0fefa8830fff03e0a3e1c0f8d51ba0d6c06c02ca10fd3a8d7051ca8290c6a437f038886690450a1d44077803dc544183ac151583f541358270417191b34070219a482e9d13241382135683e208028528022709a592a34356d880af19e1aae0d5a0381059fd66927c1a1ca7515213e438ea1ef41265465701470a89284f4136a03be8427207ca0fd0d441a850b42b083d435581b2c0d9a03813c45a458093f84e3926283f303deaa1f425e97d843ebda87284bc04d99506076dd50d013665418076da28de86bc2a3c15241006470fa1c411c448e234389235480d540d5706ad01ab81aee0d970365035580e0406c22a0c8cd244f1a4403027122719794838cd1d9d09b32a09d3ac84d9864040fd48caea4e353c629f794fdc45280f7a1fbf950010a90107a436021b051aae0d5a06ab01c084f1a33490b3faf290739d4ff82995300e4f1a8d5646ab83888200d46161cf4d3801f1f0c6a45ad02d6c1d0c897a058314dfda73c170a08b804b829f023faca7c88afe1e3a13a310ff08a2729e80f1f83f02160087dec3caa70953cf07bd14f61a7b407e142c043c7857f14ea4a3dc1fa9195c051c293722bec6d4ace8c5ba7ce9584f94e95829e14f1d1f0c0f8f428e145a888b28afe78e90fcfa65d0b8b47c583fb80b900b931b6793011a77284b802a40a8b81f8c8afea37d53b5083d14285195c1ffa0d8086c146ab835681aac070213c68cd2485cc59fe1f2c0f7a29c8d39f869b234ed0cb00cba06578334c1996f1a61aac070219a4b2ce83f3539c86fd268f19a4d4e5515260a8e02a4041e90d808d576df5243b03f52147067534286a71a8a9202a30e50686c49e351aac8d57036003888891807e6080308a52850c31a916b40b5b87990a9355010cae5f61087f0583013e887988dfa437f235481aae06a8a66107b65c6f10edd1aae06b60360037181be40df7037f0388811968466480314d91125e094e0c7fc3b9849fa298812cc46b30a9506b603604b0a8200219480a74053c029f04c959af486a043512215c0cb00cb60667019e80cb40cf208ff07c781d1c897a0583013e8668c07b65c6f05c0888c643b746ab81ad81b8c0df206fb81bf81c4446be07aba11c1b4ec483024120a2b965709ee981504f404f5027ac96263cfe0802d3190b8d06520537814e80a78053e0992a54b00d4086a246a3a1960196c0cba065f833380ce40d0a032d0349c19ae53160fd50d9a037501c099adc1fa29834100517e60b06043f840b91aae0d5606cd01ba9cb14a00d16ce0d5705c5235582daabe761fa6528e295634b5ca5e09f1e19970800871ee20f1297914bcc29be0e7e439f039dd1cecd16c4b2ea98fa859bbec84bd0537284f54bb90a3949d6a5d4051ca4db04940250cb078200a1719151c0548083d235f91aa40dd2296d22a6c0a9c0f92439f2a4f523fc0afb71435271457d94a0a16841590241252c1296114b3523ba529d07cb014709a3a3ccea58e051c293a81cf8a4e28afba3650a8e04bd041e90e7c26e60e830b4756532d97693a2776466cc332e05a302d1c15f60aff10788537ca13c854204bd0aa010e7c0e7743a121d051aae0c5ea151529342b214a7071829901284f34a7413de5275039f039bda3988afb23a71303ceafc47759d4c2a380a9004bc28bf23b5c15fe11dd293a12c44767c1470a4da8548025e149e083d430982790051c293a8dd3ca13cd16c425e149e1a502073e073f345a8ff341001124ebc7408ff022fd117cbe0d4250841bd3d241db11dae50b83fcd097aa2f7159604db2cd9a654d47f508b80e5329360dd3e84f425a80a9004bc083d2aa010d848d57035701c081c360712a4bd0aff258a010d1f2b4100120f0d0ac5373041948de0061e042b9436418cc86280f8d93618a4960efa2920a20281c9c8aff94670927431a228f8147e0f734769a3df90f58ca65251c509f877d148e81dc40ed603b6256a89a3a3b3e0c68ca38290381f209b020f5e43d223ec91d560fb603ec3114411fe33a70238135e8a1d22b3516c607c45199c8ccf43342196019660cb60669833880cf8068e0338033d81a360d4a033214845a42851686893061006118d0f19e9c249d9dbed1bb19f72faa82e6a8a6a04ad8f12c7138e1de08008b8b653282bfca4008a9702a62787a56e8fcdda3692c52a3ee51cd44bd145f90e780e2ea3e90e2f68e1825ea8ded473512d4054804bd145e920f4aa8043a201ce01cf607360361342b11aae26e603570215ca1b20702070d81d050e240e7e668e8419418cc8b472378136180e749f1b26bd01d09952ec01c251c015f827902bb657bb26c7a37b517e28deb470c5b420e6f439c039eca14451c2a31304fa1c5f04fa071794279a2de532a791145b6a13cb2451c5f04004493a41c408a8a33aa2d48a2e0515c5b687ed343a47f1ce3058e9d304a13de09f2863151a8475f81d1112f450a144f98f22a8bd11d38a312d1874517028aca30c840142c1145bd09f408d30235023581d6c8eae43a723a7d168c327857892355c17c40dc607110319d650a0e1a594a21aa81b64b8d60eac517c1cfd518407370532a850c1005a2de84fa0469811a8652c1d220978097a1cdf04faa14304faa13d0a8e04bb025e812e60e2f07371fe18467038c81d56873644bd0147009f535ce13e51d1a20f5427a3f5c1aa210ae0e53a2c90a571b662408c903421fc717c31a91ffe515b4657032ac0ca807c10320b0ef8711431a924cad0bd424514358a1b08520029081488148c07b8049b831dc18f4513b457d81600160c0f77473d33c2c9d1807965ba789e3510e60d5343550359c1b540e0f045b25cb82e32307813662a8a21ed09e3510f60873073d21aa11aa68d5b4d3ca12e01aa406aa0357018a01b2e0da206e9037e80e180d67035d01b281b540db607078385c1c0c0c67687401ef9a21c8c5e062d82e9d177e293d459b830680b8885480ec932c387bfa12200b442b352225a33390cb00cef033e0341c0d1c50e9287d2152013de09bb02e221e590a200b7387dd05c6687aa434c0bc004e80f1505c653dca2e9d13f645f902f602f7813ec0f5a44f1823fc221a1e5a15fd36ee0b8c862405d3a17b017bc05ee149ea2aac163e0f7745c522bf80a904e8c04f18796a1dfd0b6a85c0dd3e850c1001171684be04bf01de0a17c0738425c02fcc4f1abf7d126581aa11aac8d5b477fa1df91aa40d570357016880e180e22070346ef858350b5a60481f28878a50b81ba7cf0a883d30ef8360453e13c6c25e8f99c11003b853c2e781c35dd1af48d5206ab8387c1b8ccafe0d849fe6435701c493d8417191c361a4250778c6687ff8ff785473f7e851d273d83f523f4a84f423fd98bc3be80f944f1e44f5027ac09ec0a7a053b03e58a1148ef2039e23cad1e26c6f1239029b481aae393642942502a82f941950ac84ff5281113e59a10246f126050f328200a171912fe04c00260820480ef88eea43ba340910b04332555f3a227c0914337946ab8116856248be206b90468171828528029302d18168e047859d35061682c216085aeb1bc61ce44c071cfd0ae62826941601ce40e7e439d22fce76f541551dee8b065aeb272603c621e615b42c720536902bec8e9ce37e0ac8057e27fa940889f2cd03b077501d30a028d03d1c60a2d18168e4f2703cd29b4135442f88a05482e2080285c6668ea25fc09800e92040b01740a048848a27fa340a41dfc8b471c60a2f8866f2cf289e970b0f28100d6a11aae06e8158d0766421f4c01871b12d4471dc10050b8ccf966809140519a3a897f026001304102405d0128b0766877511d0c767c1228a016074c2793b3ca0168c4f4b7183040142e3334759e76897f026083a48102c0b9e02e801dd117c44ff45c60a2b19168c06e843c02355c9eb84f634463136b8783cc298200a17199f2ccfc4679413d2c71828b4605a393c9d9a3acf3b44bf81300098204c2040902058173c05d003ba21e011dfccf5c09b5a1188118c4f6346ab836dc0dcc0e1b2786015689f28cfc94623016d014a4063244e7a16682174368e81cc8b7a031613c6d81ce18ca080285c646352d6a11aae0d5606b9036681b660db703730378c1bce0702070d8fe9912fe04c00260813081024081605cf017401dd4877442ad13e510b0c8b0e678813c309f3e06414ba082de835f93c6e18d4863a128c25e00188c05b40d8402e299636a40a1ce44bcc0e754f7e1ad42355c1aac0d9a06f3837ac0e040e1b0200a171918d4bfa644bf81300137e8be21c60a2d18168e078065928efe8200a17199e504f4b1c60a2d18168e4f27668eb3ced12fe04c0026082e780ee88efe43c033d70137c8462046313d8d1aae0de706f58807449a3039a18d48c1e036901c1813a489cf46490c0e86cba1b311b348d9b46a901aa81aae0d5a06bf037380de80e1f06e5837981c4e06fe038741f985f104f210d248d27469521960196c0cba06670342819ac065c279293cec9e4e8b469835040142e3231a99a3a897f0260013040ba00efe44dfa36691b36baa646ab8356816d4201b438712d290124215d2c8c3ba8875c3cda08008b47055110451123e8ad3446fa0f283de03e581df73c2a1ae606d406e701bd01c1c0c1e056302cfd121e84b004b11b7a870fafe751aa40b6a2e3d0c5e5db50afe97fb4d732771a2bec9e0835ab16d08e7e9ad594a282002249d14de053a061304c952a5806a04350a1a890cb00cb3065b032fc199c0672033101968136c89b767738d1603f768826040721080117484a17f2504004493a233c08d07eee66760faf472903abe761446c8fddc100518d4cddf0e6a071716bee0d5716c72319d1c444c0e26d12e4d941b2862c049781c010c829fb446a906ffc166e0d9706e50374815be89c6441b8ab7a749229dc0a784d89457303f3c9d4a89d6275c33a567274d6ad17e64e4d0737a28ac145c0e77473b2a63d66480d5713c681b001b8c0df206fb81c201c4407166cab4e9d039d338199bbe0a2b05f9873506d7639de9c428a2b220422f880f608f3359921377db5dc122814560a2e9b314e4c6727339601f9e4c086602a2e2d0c6884b81e3a0f2208810ce7026c7a47f9195e8cb2432d2196019660cb6067f8344c1a6c06a406770335819d40d12035113650138e10aa26cac35085c5a3319198e8cca4665a196019660cb7065d0334c0ce80688035001a281a940681069d8271c9b2810aa21a8218590bc80c072d7f0fcf0a448a4449ca628f40e81053e0539825b89b04a0b629250edb422028e1a71e23ce96b568bf302c01377c38b89cd406ab8d7dc1c442d8e4633b30389b44bf721e454e24671ca12e26f753819539a92b8457312cbd17c44e300767a1102704538b9088130061d9ccddf0e2e273509c228d571afb8fdc91c444db05b1d4df014e6a2b989c264e086708b300817e61c5c4e6a0355c6bee0e2216c72319d981c3f721d9d4ddf02200ecfa7043381d49960bf30e2e2d7dc7ebc0d570711223a94708ecf85f9cda28737a1ce99802a73d53c607d3d15b406a846ab2356d6c1e1a7946a90355c0d5c0dfa0386038881c0c0c67506993611c9b412289b98073a5ad5a2fcc0b004ddf0e6a071716c1c0d5716c72319d1c444c0e26d12fdc8739c31a94f1abf7d03542354d1aaca4cb0d3ca35480d540d571c9b21b841bf40df60711024bc3c141afe22d54dc2442b847f96d8c065a465b01a88264a391445f14dbca6e00e24e60442f8898108ae61e3a136be6dd4168a6c44d6ad1e668f1b53928d7694f1a0d572266b36896bef366e981c319e6c1e35ab53c687171899a8d570799a3c6d0c580e221002afdc96bee9fb238b89c590e6a0355c1bee06fe07114d798633a388a60741689fc2c27588b4c88578d2b05e499610b8b45d502eac2a6e38d914fd08bf445f241c408900892022a10c99b52b44e959a8cfd2225c171967aa31aa125e1e0a969f393788470702070d8837818cc8c6753d30834c3ec414f1594ce4d96bee092f063327828969a152a0ac84c10267783f3c1ca40eaf26a92215c9ab838c166b22117065e24d4863a720aea6b09071913ad302a091444320ea2a757d27b4eff60be813c84695232e80cb81209085f01d011db6cd1d8e8709b3268e935147182cd47422e0cbc49a90c74e0b71a0b78a5e3939a0e0310c8eafc2f88279086924693a34a90cb00cb6065d0333819ac065c2692283558e860d570370037181c444d311dcb87408635259c1087006a846a9a356d66480d52035501ab81b2e070c03654cf8a6910f3483a051bc44170cd0a23a71347076dc275a582c31a938b89c5906ab837c80dfc0e22262db169418cc8c67462381905193e0c9e02a522e19149c790a18d496d5443701aa11aa68d5646adacc901aa406aa06ab81ab81b2e06e1038601b281b7e0e2207030319918ceb2cc02a52327c0a68864146479b5a8493a2e2d0c688fff05879303c98a84cb245fb817f017f40bfb072f81d780c6c0ee26659a2f8838b8cc296514931581aae0f524711028b8995e04e244cd1331d0868120942b301d11195ec6f1032c01f851a260d1f96254cbd0a3da34d90d388658065b032bc19a60668090625408537814f813b4867646772196019660cce0659019a92a0528a5c60c394899503b6e2c8882821b2e8d9b46a9035680e00070e44754c11136f09b30e2e29b9838b20d57035b01b101b1c0d9f06d5836ec0dc00df7037f01c201c4435a863a7131fc992684340e814c121c60a2f8817c60be609e4331580d248d27469521960196c0cba0667033580cb84c7e090612434983839da08b931f20800cc5e124f4c6f442f0219898e693c84695232e80cb80eaf241338c145a31280024df316698da4c12718304004493a2f88279086924693a34a90cb00cb6065d0333819ac065c262b1316d119e046825001f8e8906131607e5d229479b42d18921a3d2e189645a518cf08571368131401ca5313e165527ea17168634660a217d017c60be6260cb304898508bf702fe02fec0ebc074447f1b28b09852bf130a3da29bc0a783400432c032bc19a60ce2033b04acc299290a744ed2199127b089a7465b0236811fe06683f1d4c0a1e7504004493a4f211a4e8cb6066b13079119e046825018736890601d01273c498a1e672aba5a670ee20747839bd27b249ef1d9f38c1476da2d187e5ce4b211a42bedc9e4122a583431a944748c46139fbf5e84d9cb1382200ecb9b52b5ab873fa1601ad5c9cadad5cfdfc745c9cade30c9d7e5d452df81fa60efb07cb4bf8a203252490d248d2765fb8d2aa5f887ea832c032d819740cc6066b01971c6652ea01df41e3a25e592f8097ba8b2a0ebb90ec454ec9f034483829fc127e9bdb46bf22ce8d7e42bec6eda2a853dd5040165a88efed3fcc1fc90e6a07164452a4b4946ab8124909040df2037f04615103cc351351d09eb943d040045c5a2a5c0a980a9a073da80c009ec443225e02ebe5da543e5d3a860f9a65d4aefed3fcc229506ab824fd124c849246fb81bf812c6046c047b8a158170c9aef45af818a0162e9cbb0b314b43726d273d4ff112e289746892f3c6b4b884fc0b2e50124c849265c921208127e86c043612355c0d5c07021adfa1c49069c35dd8812ed76080288eb040f21aa14e4a0d5206bb87b04249475a83e40edea726c8d5706ab035e80e04390f4493212493e403f7b35490efa07e992de1152c0ef6198aa770877d92d4096e207d613af8ccf913672c46080285c6463532d4d0a9c0a9f040b83e4d0b04176613ba25d2025f2395b0ce424b5d5ae61169258d219051aae04664465a35d81bd6089f022d093442eee92ea1227275f199f226ce518c2b9a5a5c37dc888a8a660f249fb487cb387583270c668200a24fd968486c0440b0205c1aaeefee127e8d7e46bfa35480d540d77035d0244d52946f957f468d5706d1a36680d5409be46b581b8808c884f00a950cd75c6e232e81a8e4c9608008927608a2247d11f4047e498d24d1258f82e2916468dfa462313238635216d016d43f9d0c83094a08f10c6a4ba404be48b5416800b500b4b904f04f6760922949623275a0ae94b050fd510065643c6e89993a4f211a54a078510704664b2b2253a36bd1b5022c42d49dbb528c512d40a9302a102a2824ca897a025e041e912ec0973093d835f91afe86c0436129b981aa406aa06ab81ab81ade0da20386036a81b6c0d5606d701c0877f6871208328215c7b3246fc04fd12b740e8084f6057fcad482002249d119e046803af01d840e6c8e8f64914a03a545a1680169605c02554838cc1cde8ee203b903b791da4876e5d821297117cc0be309e421a491a4c8d27432c032cc196c0cc6033d033fc0d300d3603310338c19f4069a066b01a88117c88bf49928faa8111c0ece64c986be493341da2952eca331f9bb2a7876088f6747f1a23fc1456091f4a69b3f485c5a18d118640c33030d03da91456cc120e880e8b071701d050e848e77447f828ac123eab2924f904f20fc6441e17ef60c66430f018a078904a652534328e094ee07440745838b80e828742473b300705b182e3e19d3947485c5a18d194664a6442e502e3c17240c6e07ed23f8d6e90c347159a8fe1567e81f861c660e6f47714a649eb0b939a51e81dc81dbc8ed243b421db90a284a581bf4084b82c42443e1d9d092745f184f210d248d264693a196019660cb60663033fc1a6c06620671833e80d340cd60351022f9117e93251f55022381d9cc993053f2672428642e2d0c68ca38251b21869f18c28ac145c1e826cd834004a20bca0839907560a185257c24ca8cae072903f3e510c14f82570935b28f705a02511a1228168c42d665100fe38771310c9fd043f4a50f49425875d27e20800892764fa2233c08d008d2040381cd909ec0aff25001280c1d1eaf861c60a2f882790c70023848349918cc8e9e4659818a019c60cfa0a971a2a82450685d28851b4e0b4049f745a382d181d64875a61d8894251aaed6a21d1ec3b022191d3c8df349f0857dc3aea08a211b903d41d0115fe3b0424c79279d0b400edb5dbb110c9fcbd277d217c865c465d034a8279038c145ab0edba4ec214f825708cd6465b0349c279110fe18d48fff076da2d5876ec3c3f506aae30588640d5705f104f210d800d8e06e301bf81c44470003492349918cc8c67432c032cc0c50061e065f833181a340d1f0331034781a4608be445fa2298934a054a4324078280c82893f464b0327812a604b447e5a16f008b088f7055d8b328635229980a640641449fa1908188e04a014208225d28803efa0a281023053f2db380c08288f427f050a8493a256c14b420cd08b10434025c125f8931437e8794113c843492349d1a548658065b032e8199c3400466b01970921b0cc20b400b4705a3125811aae0df7037f038886b50c97161d7014c83d8452f20d800d9f06d5837181bee06fe03840d6a10a94c3ae239183efd29788b6705c329e2149c23c7a7f483f2e1ffe045c23902355c0d6c06c00362036381b3e0dab06dd81b801b8c06f006fb81bf80e0c0708071101c504f6048a507f901fe80e5c0eba246901dc1924288570b6aa1aa11ab68d52035701c301c0c106524910cc9d279086924693a34a90cb00cb6065d0333819ac065c0906124340f50b2e702a5214c00a640f66449fa28ac094123820b40f5861ffe48fa6482a1680664e93c843492349d1a548658065b032e8199c0cd6032e048302412490c452701ea1145c95021ffe093f4b2b2116808c88790460f444687ff8307839a81650647e024fd08b404646223079087ff814a03c8431a91ffe054a4298029980a640f664320a24fd145604a0247021680168e1cd403f62594140e0209d0623016e018ce864a6364a2bbc88241192664e93c843492349d1a548658065b032e8199c0cd6032e041f92418120940650634463523ffc087c48a902a5229580a600a66029903d990c82893f432101280916085a005a70cc9d1fc493c846932349d19660cb60331019b819c60cfa068f01a9819ac06a223d8107e8200a703c88640926424926b05129470861ffe48a60f2104183aab444a4e8147ea453f9221c91268b5605a5921d81d9cb2f4429405b5510dc093f46a9b22510d5406ba122524e284e10c6a63788d6a18e46064164302419565e20e0643570356c2daa933e18d4848a240a121c91354487623918cc900c8296d510ae11b3809c8052a44f1a12a00ca02e1a0b400b4b1993a2f8a404c3abc18d4c85223788d6a18e460afb0320b218117c410655993a3819168c06ae21d70356c2daa933618d4c7294294012a03c1404e405c3231990ca0070c44f32354808c406a86c1d040042d0016a016963327641b2397c0e640806039021ca91cae93c8447f81a490d288658065b8333819e64837442b8247d3f1c8a6e0238027da3cdccbd038e42e2d0c68c81a6414230c81866061a07f32cc1111fe0acb0904a1661241a32ca1f9e13c863caa1a491a54c11444b7019601974046e0667019701fac920942490f6707b503d892790c795423741148515828b88fd847f71993a2f888ff88b4b240481e810a4c3c4a1354473f02712365d1aa406a8036b085708d9c2e41427e022cc08b44d2a8de247232394a29380a501e220b400b461ad422bec875c14bc47b1a3d394da009aa1989c6ce874f31d0474dc31a90a948a560298029980a640641449fa190816dc04a023ec22f88664e85a01ad422e1915f71d3e8f4a85a005ab02d2c664ec7c663cea28ac0e400f6707b503a781ec693c849c0211b012a4844e1e250927431a31e8c5f100ede476923b880ee413c846932349d19660cb60331019b819c60cfa068f01a9819ac06a20497231cd264a04800629016e819368b32455d854b8409e8a770a19477f0b6ac76a8747abe188864043e0e9b87208eacc12281d5f1dfa27908d2646598338c19f4152e341d05a002d402d2c664e93c843492349d1a54c114503d01960196c0cba07b1a3f59199c0cd6032e0237c241812090a6d091f9fa09d49a3b821c7165e8a6d00b6aa21d80d5086ac46a9035681ade06d806d7827ea3a551d9865ec2189197a83c888e9a0b864e6a079256bef089610ae26d00b6aa21d80d5086ac46a9035681ade06d80386036bc13f4474a079101e480f1c8b471993a4f2129200f1e45a5c2258f24a2caa1d8c16804c0ca091664f044e04a9211e9188e6c2217168f2203c90b9a85ab11bc638e426a84e851b3a135416d5443701aa11aa686ac46a901aa81ab40d97035d036d81b5e09bf6396024fd08b432a3595f04e484978293809111c22726ca4cb13680d83842b838e018cf0c6a45298324dd65435582daaefee1aac16d565510401463528355087c0d57114a87f9838b21cd40370037c80dfc0926424926a388dec081e4d7621209e30414c2383c13f129c42d588e0033240633259c018b4208b3f93070c46a901aa02ce0d7de0802c6e904d5013f00a20884b268304014fe4a1210b2e4149822d8f7920b04b31a0e050ebe18cc8c6750a7018a03e3626eb1dff09aa7c7d0a86054581958200c8e1f438823889725c0d5203550355c1b2e0da20705036a81aaccaaa08b8cabe303c96770c7f893f841f891a82002249d119e04681adb073683600367c1b560dc6095eaa8882e323078176e18220dc28dc646a90355c0d50070006cd05b55c6951ae00a94c3b94531024fd16dd1a6618d48a4e0527824fd228a0b061fbfa21fc119688b2023322e1d169e0b4a0f213100187f68af206a9a356d1aa406aa03570365c1ba40dcf07030cd2415bc84e244d78ac785830fdfd170e8b4a3c930c6a47ff91a21195c0cab032a03aec1e0c07c107f503d990fb4c3bb0c830fff232f03aec1e0c07c107f503d990f5087da61dba9e3517e6087b06ab81aa11ab686b203600367c0da40dc606a901ab813940d97036c0381836040fff233221e410b8c898f02742302c327226fe1ffe079044c78273d8b3c84a41147465503a703bac1e9e07a203d021e9116a633244f1b0c6a631a83bb81d3e07b207ad03d7916a6278d45f9821cc0d508d5346ab2356d34f28d5203550355c0d5c0d97037081c300d9406c007110381818ce907a19660311c3afa152a18d4c61407d981d581dee07ba03c6214987bc8898f06ab81b001b3e06d206e30388820f409ca04e7a1529111c0a620531822fd127e86414663212800c8406580669819d04e8a7c56080285c6463522d4c8c04897f026003bcc0f040bf304dfa365d1b368d5206ad0387c0e1c43f918cd298f46ab81ac81b3e06d2037f02fcc10f608738bcf040142e3231a90a40052203a903ddd103cc3c446ada69e51aa406ae031701b601c0c32e60a598a0b8200a171918d4c5d44290029180ea4093303c522079131e0d5b4d3ca13a1139e86ae03170228d1c0c5ee618d489ca22e4a2d6816b6049a078fa17050a4c098f02c038b58200acc90103c88d3046b012601d2e852604c786be509d089cf46d92228d0d54060606058386826b4319a08028fff020602228088c0e5e4727a39ad0e428e3f465702d4c531e8d5703690f8fc71d51668932c1c310e1c8d5206ad01c001b361f06323343b942a52bdf514c4e57218d4c57507d983edc0eac0ef707c901ee81f768f5e43d22caa1195c0d5703600367c0da40dc60711041e81394078c42930263c139e854a45310298c127e86414451025281f5caf7d6204236c917c456ae8a4e8caf432d243790cb00cb605f1034d80d444483228b915308aa207f807aba3c381f1e07b65fa1a355c0d800d9f03690388820f409ca080303c9d0c68852604c7813a18772860103210481830b432b816a60efb0ff31128e271c10050b8c8a9b02a703dc81f3c07d643d723d1d195c0b53056fa37491ba686ea46eb2375d1aa406aa06ab835680d5c0d7e07070387c1c5406f806e301bf87a3c870e0367041e80b002d8e42712d9318b3c10050b8c91fe22419145c8a168a9b02a701f591e8e8f1745a982fcc131e09c655438adf82e3231a90bfc060007fda3d4d1e468bf304c781498138c95a909d1040142e3313c112fe04c10779820481e1c8eeb43ba24dad195c0b53029301b311b3486aa06ab8358c1b460db2037f0f479139e932942c002528451c31a9894644e64657032a80cac07f807c781ed988a41906897c8b530ff3031a917e61c5c4e2c873501aae255d06f9037dc0dfc0708071101c587a3c85802266b134116b40b5b170d44cc07892d9543c44f469e75d131d14fe05260b6a231683d0431a95aec8c9f0320b12fc0f408c5e0531278e9b2a87b0863521fe01eae8f8f03db23c9d7e86852604c785af81aae43b946cf81b481b8c09ca02a52fe5909d08a62030303238127eb46344a502f88652a283e15260a8a04bb025cc893407f807aba3e3c890a3c9e18d48b532245a2b983fcc1c5c46ab81b480e0c448c42910291818ee25d70f4507e620f54459224221600797687e007a525af883d42fce23d4100511a608d6076521d391d2e8bf304c78ca54d7cc1fa00802c4592238111a50f040812040b03c392ad63bae080285c6454d815381f3c0ade4a70907aa231841e90ff087e045a98e5461f3435f90d808d5206ab837480e180702222d10edc3db42d4cf9441d481de60f7207bba3e3d0b000b5387df3f441c450cff434021960196c0caf0334047f9fc2c307808b420034465a227c583c1b001b8c0e221e2eb2bf830222ebca204def519e422f9117e88a6044701005185e8c2e43008304809d489e744173ffc906aafd09fd44387d1c448e234389235481aae0d5a0357035dc1b2e0d56038101b0a206c43682418063459a290f38185e8c2e483001828882a906206450e478244429fa0c688c735b6f9d7b8200a22cc08b4081e6201093f87ff9102884e41dc241eb0fe234787c8215fc04b879150afe722306ae0703334984f7b2b585b7823b8ebe41ad80d8004014465aa994ecb4232d5eb4765a2964319e08028fff1e2e89e640924892643d42145035f63d9a1ef50f721eb48c5f452b823fc0a1885e205992268855f50f591ba48dd646eba35481ab406ae038001c380d9c701a87b2854854c30bf31f1f43d714fcaa5385492a618200b0f1115c4857046a902ab81b2e29fa103d0cff5999868082e122a4c2e0c37e91aa406a84f1b43c121de2a538220076a835401c013cc421fc73749e8d15262a8046ab835593c6c152152b438891aaf0ede18d49b0106ab09e35c68ccc9c39f4cc9c39b435582daaf1a21d5f0eba76ec3a3e1c36853a82268d57035901ad00d6c06c006c70367c1b560dbb0370037180de00df206fb81bf80e0c0708071101c500e2c42274386238690e1c8e1e46a901aa81ab406ae0354035cc1b260dce06f101bd00e000e070364037981b3606be218b22f880eb00c6a61bda28ec0a4005210723430f9fd401ef086580e5221a610dd086a639fa0b0416d51e5e8646571a41f061e5210d94170cc3665d87216d016d4052a368f058686c70b7b05bd41ad863522dfc86bc06414316423f8200a31a90c740b6e064987ed10a9489620259094e910650bf6183c045c7ffb0ae66d4b0b8b45cd22fa94e8c1a4a1fa4432f422e013d81f9f0d161fb4c2d67d970edb421a012e00f940c1e09e424f680d248d2a432c032e8198c0cce032e03ccd0b088f1b516f106d06d283f814515bd6d83a025b54794a646608008927427a013e813de09f20a24b0c6d10140444072f81cc81c668e2e48daa4f212380331a6aac07ca0739a3c8827b23c3e18d48e522185a28ec0a40052103a901ee01f1607ba57d8415483ac10bd109e809ea027b10c001cfc8e7b0739afea0852f071e20ca16d51e51991982e32646535c48464422922648174e8c5b05ef8b3e85c5b0b8d172e07dc5c60afea020ca077245a381fb985ca96d5027d0646579481e4a7616a2de0f2507ca1c60b0acd10ae3fa8083290b556c1c42b22123b0b5c24123b6e21bc3cce7f643eda6d6642cc21679071c0ed8c2221cfd0f735fe5a10d039e410050b8c8c6a460f0ec2d16ce424205c322dec16f427e8449fa82010c828c0a02bb027bc174ea5184591a183818b608ee059985ea02f850aba14b413e82daa19195e520f1385c5a18d10bf80bfb07db2ed7d7f501065069b2fec90cb00676214c213e82daa35f70d712e3481e74899a07b3a295c4ed43c8945bcec2e080285c646352307884e8396e5fd404194838ebb0b516f02d9c84840b8645bd82de84fd0893f4320a30280aec0ba7528c22c8d18b608ee047782ccc103c84cc026c026fd0be089ef0c1d2fbc2134c2478515828ba137c116825a413e82daa191948328e3483e0c1e8284c204fa0b6a8646520ca3ca4076722d1c3c75096c4eba8b7b049fa13e82daa820208028c6a431d018b016f40b865d8722da814ce2f6c4651a203c0b8c84fa0b6a86b8920ca38d21e5e82f6c4d945b5409f4191948328f2903c6431a916ce0c462cbd05c64f6221618125e134742cf306cd0ac20bda0487a298c651c1a810d4286a2432c032cc196c067206718349c136e89b64a540fcf426a41d6084423ebe18cc8c67462f41319b543fa283e50394883ce8a3b03e101f107e82214e5fd401c010e028ed346a901aa81b9406f206e7837a883f20f7b45a38e30517c413c846332319d0d248d2a4316031780cb00cba03d6304c4198c0cce032e028ac0e7892097f0304014635307a40c82a75d4623016d04fd8a7e84319217e00b340b234593215d8106c156a0c581ac483210c6a60b9a2f8820ca85f802fb01c010e028e0646a901aa80d5c0dca03790373c1bd40d5b20d5106f082a83fa820e3b06400c82a80713aeaec2d0b68063242cd09fa10aec2c8e82643b6e1716863448ef9070117ee05fc3b09162e45a3839bd23943b3e08b80582027d05b54664ea55d0eb5106b040623b6e0802862c05bd02ced0b3c8853158d3c5e127f0c6a460f419e8635230781f163fa81c60a1dc9168e07ee60c3a160809f416d520c801905500e275d42da018c916f627e842cd024fd0c108b23595c075c8ec1418b016f4063245c32ec390b1c1b17459da2438563430781d1684f6021a012e0722c89ef20be218b00b08b5cb0c650c6a4320aec2d500e275d45b5818c916f635d9127f0b8b431a231a918cc8c67462d818b018bc061e2098905610c340c3607c583a2d7e823fa814038190509ec077243f72311c086804b805a38f94c3d5505507e823fa820a70edb87c3039e94aba84f604f784f683cb431a9183c28070320a1908188e05844573104c917cc0fcf09e42349d1a548cb6065d033580d44065c090604c942412401c427b09ef00f608f4b4515a8c79018b8c18200a31a909f4255d1fa0885390c8296d503802311c0c9006220647835480a949b5a06c78365c0a6884e244e32857009e004cc4419046486332319d18b6062c500f40531a55040146ab035e81b340db303810386c818284f4027b029e814ec40c320772234c08d408d6038c03a8c1d7e0ec603ab239b91d2eb16612848717135f2058203a423acd10ae074e475722d1c4daaa883279140261fd3083541cfc873c074590354737c163939ac31a9183c0641470fb037d1aa40e0a181d0e1f4388235480d540da206d50383c09d4b940053f89e782e3241944a123fa60e2e2319918ce8741473d01d1010ae0c5b062f02d1c174eb8c14625100709e441d507f4c39ee08008b8b42e32ffed17c420bf06332319d18b60c5e030f02e9d0ba805e0062510289152e0a9a03aa01ee00f908f9747ada3d190a283fa61fd4039ed1dac8434025c203785c5a18d1811e861a061b018e00e640ec607c581f710fdc87aa5fd30fea01d168772421a012e0168ef94e124e86346032231c81cbe0ebf07c3018d81f6c8fda47b3a3d490a283fa61fd401d111dc48434025c02d1c08e004905a002333d0cd086580659832d8195e0cd3068b019801a0c0d1b03480199067e80b0b02c6222fd33d0af7204a31a0a8200b014511a6046a038c03a8c0eac8eb3474fa1d3962cc13c8428a01d211a548b470238032e840eeb4ce124e8634600224f210d248d27434a234a90cb00cb6065b832e8197e0cc60667019e81a340cd603460197016164031451d81478147e0f7b43d621e857f5005140769a11c04ffd00a110ae056802b3100ac2412ff4e1c7c872a5025bfd3a012a43e47f4c38ba80443fd34b380edb89060fe98803893da200b8efec799c39dd1cec8741451582d1d441c10010802892749ed046d575ee08bf4799a27bc137e8426040f2207c101c8897441f81284342ebfad3f770c1e03dd083791c3e8d5206ef8fe983f44da96084c207a1ca43fc6442b8ffb40f7407c803ee03ed81ee607561fd30ee2c1cfcb6a80ed93fe443aa03db80f700fa61fd30efec771613881dad3fdd1fee23b181f1638c152848ee2dfdcc3afdfdbcff5d1d46315b5fe4adaa0ff7cff5108683fa60e813fcb08328fe9877f60c66462d8a1481cde93dc1d9f0a3b1dc58ed38200a234c124c1d220eb0ff06417ebb0705d3a316ddff41f287f6e3fb047c581f717182a5091fd401fb9168e1dca1f0c0fb65c60a94247f500fda45a38ee29fd5a3de87f54e306168e0a2b1ec53fa672dd3fa7076da59c1dc5c2d1dfd245b5409f4701a4a123f2a13e613aa1d560f7371430fb65dbb0751c7db4387d0e248d520357037e80d844a3a77da3f2a13e4098f02930aadcb3fc1001101c8897021008ba838021c091c0c8d5206ab81ab81ad406c006ad96508200212e03e1aa0b9092104f6025c35e884bd332a9fbd907a85f98d83d3c6c35f90d8086c246a90355c0d5c070c038101c4906f431a917e6051c10b40f19c6bee1eda483d0b6391aae3936431603888125e1fb44320a8379166e1bff104c07008200a1c010e02870246a901aa81aae0dd206fd01c300d8c0dcf07110b63918cea7ec1d8729d75170c8a67062b82c7c15be8ac74429810a025a4355c1aace346267206a846ada35480d5c8bc208008b8b4423813400ad485da17350b8b431a2f9590b940bf6078383e181f460feb05c782e480c6c0c6e03f0a26cc1ff48cae028e0f91c1fb48b471ba422f887e180f3a5f89851ed14de053c1a0021960195e0cd30a64a429d11be46de1a6c8d3b432c032e8195e0cd3066590a784eb027bc7d9685080298026a87d9e0fe35f7ea28b81ea4be3e47912355c24da9d0a6800b6c816c60acd40cb0147b4669833bc1a2c068e0691034f80d40053a0bcd25c0818ac0ccf4334232cc196c06600338033d81a360690034f01990117c88bf5f6a2fb587db019e842c4049641594677e0c4292a613fd0400441184c697bda51210c42846e083790e685a5831787a36be542db50f6745158d0010cb00caf06698338819de067c069f0d7f428f68a6f029d0f9e513ec847012a0246e9199e866846692229819660cb6065b819901a1c0f225f540faa80a1888fa725b04004210152e831522ca87d428b2b0569a2c4c24b2e1de18d4be6b5f2ba1c311c348e1b4387218781aa406aa06ab835680d500d7306bf0362c1b3c06d40380038381c3e0e2706e30366c797a907a1f40a14c814cc093f4320a1818b8c410050a948528195f024fd137e996202132e4282002f9b90c54aa83447f819a1341c9fa7465b010800cc846d6662e850a423f152e8200211c04a8091ba4667a19a119660cb603320f95d0c3c0c674631a2d2c0c500fe34a2425cd520de04202a4b2f7270ef0fd27c4f3e030db534ef7a370a2e02380d0015ee4049048dd21960199e958546598149019ec27fe0b5026e61e8da41e81aae1f4759950ba7462535b9829312ff83810caa1080285c646b1036681b6e09bf44170132808828ba74317324b836129b980d5c07ee4389083643e360fe647b5228ad7bdc1001124e93da1f05a29bc0a74053c0992a8be52a5806a04350a351d117e86580659832e8197e0cce03310335c7c1a8494025081161107e7eee0800bd2a124f3d634fde01f790fd48cae07cb01fa01ef4f8061aa40d97137f0efb1ee783cdc7bc43d1b46ab81c081c361065028e0f5a8794093c843492349d1a548658065b032e8198c0cce1a00233580cb8369405158eddd0f288f2a42930263d3824249d0b4005a805a58f2810f348f3649e422f9817c6069249e2a19600928046e06630333851ac88fe123707e61ecc216800b503ca045f104f210d248d2a432c032e8198c0cce1a0021970117cb6940513828ac114c3d6d42a102a2812ec107a493d835f91afe86c04360a1b091aa406aa06ab835680d5c0d6f06cb836a81b5c0702036801c487b323da002720ca8c7894f66d135432530b682263c4dfc27e835f21e824f3810060802bd1b46ab835c81b5c0db303810386c20ca051c06332f5a8794093c84349234a90cb00cba0663033386800865c045fada501456088e1eb6a2a2812ec107a46bf21b094dcc0d5203570376c1c4c07121ea1027e81e2487a053ce1af9878da1ec14e843d2e168e3d61438921ab80d84107a13dd8fca87cb03bedeaec319918cea0de106994bc82e3231a97a5685a01e5022f882790869246952196019740cc606670d0010cb808be445fada50144e0a2b0453022387a868bfe079da27bc89ccf4cde9e4171918d4862e062d02e9d6dc419061e6689ef1967a355c0d8007ea465701f9820f4680218d48a4603cb23e3d1eb489ef1dfdacb89951c8a51e93424b9112e895704111fbb83f5232b80fd01fbc0e2e2355c0dfc0f7a06352aa007984d6a25500a86e7a20bc8a45f1031990e18870e46a9035680e000d9b795136a54df401fa0086813da0799af3f81eee07e004f78efed39a81fe606ab841e879dc8b471d858fbe87bd01f9813de3bfb4e6a07f981aae107a035a0367c1b5606fe07110d72c1f948b471b4ca2f886bee319a0c64870c470da1c391aa40d5706ad01aa01afc0700070f81bf81b360dd61e550f3050a90054102a20f34513e409ef078d216001f5e93da1e670c6a45c52171116b407e803ef22d9c3f06ad8603df21ee976e8043409ed02d1de5042d685c54f2e579780f3343f404195afbc4f69b52c3c690b001e3278fe3cb149ed03edc1f660fae43dd041e950dc1fa020ca35f7079921e581e6e107a4ee93c8a45f10dd3c138c87e8078dae2f82e3417196bee38be1e1f1f8c1b2e8da51a8642f8827908c634349234a9298e870c470d2196019740a2b06a901aa8199c065c07b5a1aa00db40db264e1229208ff362a83492349d1a548658065b032e8198c0cd6032e3c698200a32b80c648bf3038621c391aa40d5a03540366c1bace58a14de053a029e04c952a5806a246a3a32d81974065a066b847f939a45e9c200c1aa11ab68d5203570365c1c0cf13a501cd6ae127e863a029a208b84b9012e849fc1c001b360fff02712271971a4099a0f8303d990f508a57081184984825417193ade1707138d0b8b45d702eac2804171918d4ae3567a904015dfd86b892088bf2a6e68b65d70db0b8b5dffa3fac171e3b7607fd232b878028be202fa0ede813de22950e2c8735077f69fe6024922499361835f706ab823dc08d80f5246332319d1b3e0dab0378037dc0dfc0e221ad4218a00c3c04014635230780b08a8561b520190535d80f6743270327c103c9ac1428a01529103e04b005238279d133438774659833e81a6e050c4537947b9c60aee2cea3c3f49dfec2f5859f4ec100fccefea13dead0e76ec07ea46570efa0718289ef114a873503fcc0492449323f29354805a11f970ca60653814f00a7cde9a17c405f405f302f8c2790bb7a0349234991a4e8d2a432c032cc196c0cba065f8331819be067a068d0347c1a6c069a066b01a880cb812b80992842f8117e88be4453018d118d489ef15a1a8a5438b21fe60e6a0689c1aae0492449326c306bee0df206fb81bf81c44046c0633a1878774c87b0542b03d2d0a2806414d76032583aaa8c170639a207c0c2c8c8a2c3704014ea703ef9351c3936440f2128035d888974321144087ff83fc80ff40eba09ed079c9dc483ffc77203b8d07f901fe823941e721fd60fee08e50f379c60a757d76f49d6a20cb0fcf1dc1a197119740d2a07e913c887e903ccd279086924693a1960196c0cc6066b10a78ebb875a84028837a214e3c3e1ca40f7a76cb13c843492349d1a54ad7657d801960196c0cba04f7839e9198c0cd6032e0429c3cb41fa0768438c903f5228e84e76ed5a1716aa360c690d77435f235480d5c0700070f8387906e4932c4dcc273646ab837181be40e221da407ba075f2253e427d09b9876189cda1aee86be46a901ab80e000e1e44753b215d9faebc0803428dc76741670421f0ec306ab42d9c2ce086a846ab235481aae0dfa05c322dec16f40c6a436001b101c442774449fa190508e8396a4577059c10d508d5206bb81bc8fd24ec750f0c8cae051d2744851b8ec69762c3e3a762e3b155d8b07fe87fd232b93a24ec45195c0caa032b3af69d7c810f84e88ec2a0d8006fe72d70d57060f24c583f221d9076083a3a0b8c86240ec68b279c9f24f210d248d27469521960196c0cba0663033580cb8ebde15cc0b6775df10be69453af407bd38c987c7baf299578e7a8635219053f72388a0b8c8c6a5cf1a2f8875aa85d205d3018f80e68063c07ff26404327a870c470da38791aa40d57035701aa00df406fe035f059c0170c9ffe09250e5303f403e58758c3ac91d672a7e47d9ce77c0f740a371d3f8fbb92718b86877bad8f008809ffe080285c64c808ea7112f6097f0260038d81d240ef2077983bd80f040f07078503c39279086924693a34a90cb00cb6065d0331819ac065c1d53026fd09f409ef07392429c7754365d1b348d9b46a90355c1ab40e1f037f01c384fd82e1a73f23a6242c10ea251c8c077803dc03e181f1613c843492349d1a548658065b032e8198c0cd6032e3a4b9d3f839a81f56076407c701e180ffc0ffa1413ae9ac74749b984e88273646ab81bf81c440b8653f621c311c348e1e46a901aa80d5c0de206f301af8161c398a1d052a5283492349d1a548658065b032e8198c0cd6032e3a3885c5237e91bf686fe46a901aa81aae06a806bf037880e000e1f0364037981af40d9a070d82c38749825bb5bdfa88e1cc5ce79c7c7c31a90b043a3b451d814800a420ea2049b831e81cf48f8f4ea48429c2ce0079644f7ad7683a021ef01d5e10be08538e8890fd485c653f122e6c74528d5706ab0386c227e8c6646230315dcc4c1bf81c440b8653f621c311aa406a82ce13a0446ab81b000d880d9f06d581bf80e100e2205c32e8214fd8870c470d238791aa406aa0357037881bcc06be05870e62809248926423a39448793a3cfd13e4396c49c70d7a070d896ed1afc86c246a901ab81bf4071205c329fb03f5431a916b605ae03fc22e191bf48dfb437f235480d540d57035401c000d900de606bd036681c3616701cc5a24991896dbc61ca407e6072983de9ceac160017148dfa437f235481aae06a8038001ba83e9e9e6e080285c65cdd8e704739839c5454d8153871643e4a0b8c8c6a461b830e81f74a7b242c039639c5a028dc1f5e8580665b05c64635217f817fe0fb742c02d7783f403be80f940fd307cb03bedcda4cabc3a34e69c735c0e8e42c10e5dc09f4b2c2147439a91265859c02994e5d20b0439773f9b07ea451d0e685499616701aab397485c5a18d1732a8bf702fe031c80ebc13e01265859c01e7489ef72e939915265859c03f42e5d20f7811ca0799a27bc4996167072e927c7227f08eb327f04004200a249d18d486414d9ca387d12a60d520497235dc1bf4106f05c32203912c6083a082d092382c1083d539be2e2a3c7407ea514a89b9809249e56127f0f731c508e7e823a36f289508b868635218e80b68275d45bd824fd14a6bf3a5ae2379a15c4857042712271908540837103d094a127f0e1b470f264ed1aae06ae037f01af8c84438b81cfc9d45718305c643542356d34f28d520357037481c0c1f200571215c10aac05ee174f04014354035f8fbbc27bc79bc1719183ce2f27126a292217d0aff03a02bea4bd0c3b790b421dba72462e2e0d800d9f06d5837181be406fe03840792049fc1608badc11f9c5041001171685e602f40134033c219d002b521050407432bd33c29520432c01798a65c2e2d0ce48ce6432c032d80d24069c09550b9a83cf2431c87ac3f481f9e07bc71eb22920aca38938200a17191aac0d7a037301ba00dd407021adfa69c1124c84924f900e3f4103c8853056fa2efc55bc10050b8c880f041b02b7d0bdc2b1e136eb8cb136d243b1b6181f7971d8272b114a0cca41d1cb39868bf04f6057f08a4871cc374f1c71b5ab828e064050ec8e36e1d5e38da5b5438938625852a86aba4ed828e014603db4e21831a447f9c49ce1fc76dc249d0c688a6a052d814b8125ca74918e7207d138d0d9a0381059fd669281f6717e249a2b28d28a08009f2c17170a8f08032387d1c44871246a90355c0d5c9b5e4876e2ee664e3ebe2088bf36099009923c770bd3183533761b6823f486dfe0f96077db8af845189cf877baa785516c3e4d08800580542137e147e786f9870de0eaf1c3e8e28c71420e7e451b816000880e1ee1ee6844070e938936d4b040046578198419a6e25208008927445fa41bc1046092e428025918669cd19c40748a487112853e0992a1a811a8e8658065d0331819ae9cd20c68b62a495c2334d19ae9ffa032c032e81a6c0d4732350a3702203875842b828ddc3d45329c3acda9515cc374f70eb0670067b161b928287ea87b9a28dc1e2689f2147087ea82b20e1a03a0429dc1454df760a78053e1bd137e882002e11510ae085b043183abc101c8caf4659219690cb00cb3065b0331819fe0662068f0348c0d340cd60351028dc0f78126f095c06785264a07ea5bf587f011e668f1b44a9827bc42d0862a5eae0eaf03de02e2d0c6891dd1bf40d974425c233c5bde84ae06fbeb7a9445fa19601a1686864ce8222380cc2068e069101a481a660cb3065b019801a360690034001a70146e0c2f430087ef06fd8967043542354d1aac8d5b46a901aa81aae06ae0370837281bb60def06fd01c301c2e06c006ed038881c0c07ea59920932c20ca2fa80633a31990c3c20d91bfc83cc91f7c8f1a526ca1788182e8b9a463581760cf444db11e668f1b43d823f291f968b7f02db08015127e8c9604a98586822c41fa91e6689ef11a4231a829f04c950d4086a2432c032d80cb4df7e6e0a37c16f1f0cc6068537a9820022e2d5354233c50970dea51a148d0b43432343d33a086580659832d819740ce20349019c00d380ce70617adf0d171c0bb2026d2108026a42e2d2af26bda146e37a70fd507e453d11670820022e2d19a6866a466b2335d0cb00cb3065b032e81a140d3603420349c1a8e0ad74a3a030b917960421157f056c5b6e8ad799cc1670831a2a44454d2291d18e704004493a24a86bbe8f7345730ddfd0cb00caf1b6d2dde519cc8ce7465b032e80cc80d0f045fa10482b6428dc6e9a376e43e10de2115cc37706bbf0f764fa38a86d1aae0d7a06c9036681c36376f124d0cbf0663019c81a1408bf4d65089782002db69101c8ce64673a32d819740664068795f6909107ea9bb58f8e9ba737658f81a29fcb624419418ce8c665b78aa1491894dd4e0b8c87ea4fb28dd441f5c9f47150da41941aae15411429235e81b240e1b05cd8249918ccb6f1462b87fd93ccc2b982892941613e43c6e6e90dcd60d5095d049362354812c675ce1716863445fb817f00ebc07444615a34d90d388d3b4b16a1960196c0cba04318334c0d0c0ccb0d02056c8757b72d88e5021a8548212b81149aa444523a4c960b8c87ea5b8d0aa341cfe9f47150da41941aae15411429235e81b240e1b0e70224996de28c66428211ad9212847286e2a250544f78f328fa38a86d1aae0d7a06c9036681c3609265b78a9e651afc86c246a901ab81bf407122f0504f408efa28dc6b50b33906abb6fb857d8d1811aae0d566df316700e2e07ea83a022bfdb7ac29780b74257e146e0f96077db6e6845136e48200a1719409889f208328a14918cc8b9b05ef01385083413326dc29f4f1f5f05b60294095285b5ae3287d7aa7f899dc1a89196c83b2080088bf5a5188be8200226dd136cb6d34332232d80d0c8386080088bf552188be914a36c2828e07fe831a2693db64c18d1204633d346290c73867faa98daf8c9fc90b001f473e41058054a735c1457d8da691d5e36b303de03f49b55c27bc38b89c591afb8355c5b1c8d9f071136a485c5a18d117ee05fc03a223b8909ec2f7f23fd0740427b03b6d23fc8434114906fa07d7c26a80a60173a062d018b809c8208b4049048e44ff210799a946f981d5e369107e936738200210884d3c28b84f5827554a810b8b431a22fdc0bf80bfb063903c1c1f460b9203a223b89185684b8069b234ed0cb00cba06578334c19c4067606658d7f54e68053c0515828b865e0363a4d0212649b3223dbc0e7c8ed7425c0d9a90a781325490bb4009b1503e4d0b00360847c9228b9a864d84114ee053c076da28ac145c07bc6cad0caf432e2196019740d0a069b034a8dfacd8f43a04d9305aec8a620531824fd3f688b7e504e831796c74171918d48c1e053f8293c149c27884320a2dfc29848c5a0651a1c3918368bdb3865350c6c590ef742c0077c9b19216000fc88f5f47a527f7c1e64a7421e3507a447af23eed0f30878c4a24a742877d8d87c7d7c18d145243612432c033181a6c27344617a335d3ff40c07242505800df421ec10fd4a29219920d6904f1a3612432c033184e6890da34010cd3035034059b068740999f9a7984f7b5f7876da12e06bfc858003de0d0010cb00caf066981a480d4035fd09928433c682c3ebe0f78d79a0d388d3b465b032e80cd00ccb6bd1070c4387235481ab4070006cdb2b5867fa1a010d028658065b032dc195e066806650247d6b7a12426800865806578334c0d4013251a0287de87b9a9c287bb41ef01f5ea6cf0fbd278d3db505c6463527828193c1ae145bf2192918b6059a02bb02e9d1646870046a906f2863522d9c188c1bd905c326b854f1086414328029fd0514ce580f78d6de0e040e1b3edd0400445fa22f910444a120802841665890eaf6b6b0aff4d9d34cd453b029dc0a7835780737a1dc81dc40ed71acf07ea9ad42355c1aacd2e21b8c06fe08a12d6882e2427c86738cea618d4a73e48c2a3288b31cd2940ed88aff17c1a56a83e8e2931150da3b3d1aae0e1b1a50a9eec20ca09ef042b81db918ce8c66517726c99114c0c121ac081da10a280ed24298026a84f3c171918940ba745ef0315c13ce9338453f816d8b6242e2d0c688a2b05170d3b46aaa861a03ea01ff91ed487aa59cc0d1780fdcb55703ee2d5951aae07026a5106c0037f038882284aa1b02e22ac6816be0fc645b983f9966308aa209272f539a01227c83c9410050b8cb54a454d815381f46073e43eb2d4301f24b3a6527b34fb5a9983fe80f6cb50c07ddad4e91aae0dc608a12a86c68c633a9079fa46150a60598e1aac06ea038109e344f3027565a31b3a99a96a3d49696e345e07db22bfce434d4306730351103d22d49c7af4386da6f4d48020ca34ef0360037181bee06fe6a2d07004380a1c091aa406aa06ab81b841bf40df60360038880b88ab1a0a248ccd03c649e346804a80046ab8ce859d4c1001124e8aff119e24774425c1f8c0a0fa22fd0928106f02508685d107e080e422c2753065941d101d1c8e77473b2ce6068be0e7e5546839fd3e8e2a1b48328355c1c36d37610ae048c03a0247f90860042c021a032bd196486580659834d81a3c12aa1a6cb48a88328319d18cc8c4a0623935a85c5a18d11866061a03ea01ff90fb88bf30abc09fe80ae09ed11fcd0fd205c5a18d1694c8bf702fe03e8c0e888ee2427b012e0696034bf1a5c8fb6857f830ad0d38962d465b04964b17cd2dc7fd49e353ab4ce606804957813c6827bc3e92b3b41e75085708ff210d0195e8fb6432c0a94c1a6c07e1457f0c2b9a490edb8a7c09e35a50c104920dc4ae139a4ce6069328d571400071710ed889ef08ee8ecf950d8d1801db4a42503b62d00913e43b3a68d288571a39a13d8086811fe4218010b06906b3af43752355c5436346011490f939a3bace6068fa8d57140005124e2e4a86c68c0126f114907f7c68043eba1f76aa5303f227b4114941cf81d1cb3980a650d00838b88e7e46ab8aa34543639fe37cc34610fd5092744972223c08b022ea3da033a00fc934590e812a1b267714ca68051f6d46258355c0e040e1b20e504b868a504004493a1088101c8823137608ba99e483e58689891dd19cc0d0087d7cce60680414a2685504701a1b010011716863446152d0f02046050c4639a1798134c864c67970927431a229a80a580a5a19e5092e820022e2d0c688c1f19e9a29a814b405004639a2ec833f28414098d3400432c032bc19a606a009928d014682c0fae5a0a27d1c5436b2e108328355c1c360c6753dd8187867dc1f62337a9f8c49dd05c643d223eb93e8e2a1b48328355c1c360c664633a3128174e8bde19bca263c3c6418d14e68a13026e5278d109a275682002249d198c0cce045fa22f90920891f425082088107e095721930cce433421960196c0cd3033227348493a18d108e0049046672333d0cd086580659832d80cc20cd30330034181a360690033201a70117e88be4617aa9290928095b1541089786250311d067c249d0c688a7e48118149018e6892e42dd206e84238b328d900c7399df2cea523ba135c19e129e884f1a512613e4339813c68aa159ce4cea523ba33b304f90ce7115fc2a8547c9855e03e928d5767432a1b46ab81ba86744840142e322a6c0a9c056e1f2509ef1e5f09f204f78f0f954a86a085f9837490dd4953e1bad1f4928932a1b673d10da08e3a72e84f904cec21bc10da08e389cd078d4356d2a9453a6080285c644bf813001d240ef2078383c28102408160739213d866fe338447872553113de11dd1dd50f0e49b5a55311b34aa325f31337d59bc0f0e877ba11055f30aa321ac51541137f0bf30aa0a810822e0cc9c1df6040142e32cda91536054e104f83e4909f4087f25fb333a42a303ebd160ccd9640002e2e10fe040142e3269c51aae0d5606cd01ba80e0433490571215c166ac883702f0a78f8200acd4009c0842a103d0400420814f082e32cd2415c48570427022abc17be2e9e37b4171a0b8885b425e108ff5e510d36434e21960196c0692067314a9862da7c683cc23eb909f0cc564e4c3ebe66543ebe1aac8d57139f2461514cc59a649c246160cb00cb6065781a4819cc1f1e29531f6d46ab83558fdb42c1809f4087f4eb1056407e932f282c12a1b8354235591ab68d5206ab81ab80e180e2207030419418ce9f1b18cd057e47ff091f53738a1682c109e8953d4100518d496d44b9d014a065fc893f43280183008b41aac0232212d111340486103d0b5602d402d2c0ee48fe657bd87ee835b01b001b8c201b449fa11680a641ee608c905822e2f079250fe2160965143f3d974413e9975c29ac145e0a2b04ed24ad04d3c2d58087c32da4ceb32af24cb0fff3605040142e3213281326a86a1aae36ae19fe8680432c032d8195e0cd3033425408200a73503fcc1c0f0f1d01249127e8482025802079113694ea1aac0d9a038132b582e3231a918cc8c67432407c6c0c82b2c34e95082e141f05c645cd81780136426fe4f60152a09b809cb13c504014459813c02cb6207a0d6c06c0071121408271297644e3435592b4e8d570497965684bd0caa515f6058207292f8492e6a6dd994d2f2986ab036680e041ae24f85991982981313820021005130c04c802802207911c6083a101d0ae618b52289c0eb0c9ce16ac941e4da6271a0b8c8ba7438021c051aa406aa036c036d865100a2342a52293c9ad431a914fe0a63397b0c6a44d7818b80bec0512436d235481b2e070c04dfa318d188e0a06258105c646d9836dc0e042e355c6f0f7a03f403f4d931410010802b267040f220e8135c080e42892237d04241001103e2ede0407223f8fc7490ec0fcc0401592ba122864b2881a027d010f9337413e8087c63f21db68a2b0517013e99244171918d48630062d018b8245a864146050ba78200a212c084c289a647c324507cb2fa18200a10301034088a0445839ad62ca232a1ca607ea47a5a16a016960f96077d8c899639e3229443b05b5563ac86a846a9a16d81aa406aa06fd037d83c922e1e42742e1317cb31d6990c8c8752daa86a846ab235481aae06e1036012bb909d0b84c5f2c31be127f092f19088b799427404b017098c7b024e4c71e18d488760b6aa1aa11aa68d5646a901aa81aae0d6a06c30365c0dc20dca06ed837e80e180db60707838ac1c44054a452781498633c31c20320a23290b7c045a03d821719183c0c5a0651a289917b6306e63ac31be18e7224fd12c604b016f325b550d508d5646a90355c1ad40d8606cb81b841b940ddb06fd01c302c10319e0a950401453f8c73c2ad6886e16f32213d782429883d84c6f8127eb1c746a901b840a948a4f638506a806c58387c5eb016d525c10d6a06c78365c0e18c6ca1afc86c046a90355c1b1e0d97037081c301aac070202a525b558d14100523168c6a46a9a35591ab686aa06ab81ab80d8c0e220703019050b7c04b442300bbf132329065171810188200a31a96324081e46a9a35590d540d57035d038880910b1900c830401442711a18200a307812c604b00465a212c103c8d5346ab2356d0d540d57035701ae80d8c0daa0707838ac0d800d9f06ed038181224ad8208328316818c68ca345030306d135e26fe0a24851043180318814fe09bf53698a0b87290394c0eb0c56a0a1c152a1474248e1ad486b646b7235481aae0d5a03800387c1c360dfe2f05051c380d2fd0427a027a814f40536053903e58080285c65897225fc098004c1074903bc81de6078203c202048173c05d0077521dd1113e312f442b810f80ecc8f0e46570af9d5624845a06bf235481ade0da204e7abe900a4c047816720ae1477f4bf24b8bc171918d487e61889217f817fc0bff0300019000b9c0f3b48bc83c8d4a8a8d5706ab01b982daa046646b5a1aa81b4606ee04e922bdd15ec84c805b38ab686352c21861aab1014290029180f1496d5444f81aa11aa40da203708273d09bc255d46570f8f8b6aa10f810dc087603542354d1aacaaa946a901aa81aae0d6a06c3037281bb60dfa035d01b181b540e0f03600367c1bb40e22186c0401861c80f2750a68f3f828e0932c56342ab942b90be30127eb0da4299065896c141d301e56ab821e7c8f264d84a14d82e3231a9618430bb461b818700ec40f8a079f25c5d1aae0e1b07ff232b80a3806324c81216a057083f7a08028c6a429001484148c0c7a1818879697b08acf45f3a100616510c2d0604c3c3e0b8c8c6a444f811995f468d6a46b5a1ad91adc8d5203550355c1ab40d7e06c5836780da806ec0380035780d700d8706d1836e80ddc0d9a06e3815c85fecb00c05b5816d816ce1f8304e501905127e8a67181ca132023d825c744e922e9d150e0578240b08571831a171918d48cae1832a30dc0c380c3b063f01d881e7c8f264c81248252e2e851c0657a355c0cb00db306db8386c199c1b08176d018c958508f5647b5a16a011fe1f1f1fbd2ca2559b078a87e98171918d4afe9181c03c3d0f2c089f17b08acf45f3a2fa34233235a91ad686b646a901aa81aae0d7e06cf01bb00e000d8706d181bb81b3409ca02b90bfd916d605b605b387e0c0c82893f45338c0e54b8e84c808f602a1c9514bd617fc4100518d4b026429001484148c0c7a03c52227c08cc8d6a46b5a35480d5406a8036a038381b46bf4a2f1a2f610b9805c5d1aae0d5606af835c81b3407020b602a9e91ad48d6b46a901aa81afc0d8b06cf01b500dd80d8706d181bb80ae40f1b46352227c5fec8b6b02db02d9c3f060641449fa299808b404b457fc2476109900a870491028cc09d488f32bb52f6c0afa05ac8200a31a90af48b87457ba18180c8285be049fa14a012a48836058f2f96854302a2c19542fe3444f8bf8423343c3d0f145d6e08028c6a46b5235ad1aa406aa035401b501c1c0e1f06d184019148c079643c52972d4b8e59e20fcc243b5f83047412a50401424926c3810a426ca1aae0d9a03820307809f4136b4270214702fd4bec55f74181f07cb2fa9821f18ef907a9ac68c9e8ffe8635214800a420ef307b903e1c0f8c0f8f45ab2fb087bd2fac827d014700a9496d75aed0f9617d4abe0876dc13e97d0c10050b8c882f0ec70ab6829409cf823324a6965843bec0fd00fd316be07ea86fd237f91aa40d5a06b72f5c871b0bd5c3be4227808cc8d6a46b5a35480d5406ec06e581bb80ae405c642db022785b0a4bfa1c668b561cd5076445ab0e8f936a87de97890eda83de03be81f9ebdfa4db030ae1ca4bdf2149e73da1fa4bdb60800ab3517b90203911fc0abb02cc21a395c56347a11be0aa7058d280d524b8346a5eac1faa08028c6a4354035f81b160e1f17ac02079127e8641448710ca837b237b91aa40d57035b0232d08cc889b044f05ee0200c2b9965f416a016960eaf5e93040046852342d0cb00cb306578346c101c88df05538b1783e50ba1510ae04fa0200abcb90ea40ef307b903e1c0f8c07ba5546814701eeea55d4370a37191b8e8d5206ab835680d50070006cd035b85d10ba820eb00f96174f8bc441f5eaa8d0fbd04004493a1a810d4286a246a3a196019660cb6065d0333819f40cf2066b8123911be046e0238053c1125c89f6041f156e82bf26d5977603edc1f740ef703ec214700802aef244078b7990802884f0459084e85df88d5206bf01c00127eaea0444f17a286b50363c1b2e046644df21389113c05f802fb040602664100525302de6509d0b8105c26207a2412885e0433032bd0cb48658065b0333819ac120c07e5a14701df607e85db3046c023803d591326283a1354bb2208028fca47e98bb1c5bcca13a1709811991ad486b646a90355c0d50070006cd02079109eba820a60288a0802889b044f0227c5d6208cb46b5235480d500d7e040f224fd12a610c942370123911ee08ff028e04b315bcc89ae1ed704015755820792530051c07e9ae048200a213c1164093f46bf21b011aa40d5706cb81c081fa6051c35c50401463522d6816b6078203fb03fbc1f668b8746fd21bf91bfc8d5206ab83568551a051c035401c001b340d6e03f026b8911968466442792908200a31a95cc42e4a45ad02d6c16bc075c03c103e781f668fd743f822e1d56522b35171c0b8f81bf48dfb49e6a35480d54057e035401bb80fc084fa1724a20e81576081e456b2226c0aa015ea08028752077983dc80f748f7f43df2b305566a2b29027d0b9251074051c12aea1b851b8e8d5206ad01aa01adc081e4b6a8226c23341fa172341001101c881f59992da5027d03f4c1f2cb8fe122412d21b3c06d4551107585c4f0d0a468721960196e0cd306692a838a64207a85d3a26bd041413281894283a0d54386a24000c0a15f505c645cd82f7809988a0618c706580659833380cd4aa0e1df62e2455948fca87d7a3f29565e8ae61644010050a382de6509d0b84c5c2e12981702081e8200220e8101cab351f97089b0233235a91ad686b646a901aa81aae06ec038001bb81c160d9a02b90b714c8cc17190d508d5346ab2356d1aa406aa06ab81ab81ad40d97036e01b840e180d670b8b8381808cc88b756dea41943232889e02590190809c4854a4295228185b064062080285c64465a84e81ad48d6b435b235480d540d57035401bb00e000dba03770382c1b34057208328646509c4adc5040f21360174e84ca0f1c8178415ec8af3444f02dac0a54606e08028c1e044d8473c106e057a457b22dac607c18d118d486a846a9a35591aa406aa06ab835a80dc20d670233222dd111c095304b3012c8261c960802a522d7c0c828a4709851a07820021008103e2d2d1f5f04fa028e082e120ca870247032355c0d5c103b46ad96d5829f04c950d4086a2432c032d8199c0672032d272985f981470633434d90d388658065b0334c0cd0aa0e3e409e56156c85de15ef0bde18c7214d022d01390096889e244d50912950da9e881aae16d5028e1c5c96b91720828e1c5a954481470aa6422788ab41bb921722e2a080285c64635221fc5aa017174320a355c16d60d5606cd01c08103c96c04459826ac1ad48d6b46a901aa81b3c06d4037601bb85aa404e404f12150009c49d6f2539089f030315ec8533010050b8c887f0b8ba355c1aac0702040f25b01116609ab06b5235ad1aa406aa06cf01b501b4609e244f3a13910c181eda444f82e9d150e0c0b04c904ea83492349d0cb00cb606670335892d41001124e8b8b42b20b3390ca40a6f029f0aca4264a86a04350a1a891a8c8d47432c032cc196c0cb7065d033381a140cee03420196819d60cd702482247d08d808de046d0209c4992092e42b622b5912a60957047d02afd2dd0075802f4013e8200e0f7a0bd0ab3d01cd60ffb03eb01fe01e1c0ffe0793a94dc79fc3f4c59920f960200ab3a508180e63071d21c791c7ea7420e432ce407ed83bf80f1cab3a1fad040145b3816a017148dfa46fda37f91aa406aa06ad01aa01afc0d8706b7024fd113c08ca4233225491094052803ba081e827d090ec0fd00e5359890e1b4f770fd742d4014712ac47d1c20ca82e20eb007e607bd2cc0965f0f77965e81f790afc9c1a15cc0f9607e983bec594a0f3343f52b2141f948b6702d409e882daa0b8a4924a37e91bfc8d5206ad035f81adc08cb4233222c890742758594207ea428e2b47964f8b2207e54100516ce07ea42d409e8852620b8a440f237e91bfc84260425035481ab40d7e06cf035b81194889f044f01390127e853213c52c840fd50e2246aba43a96032bb6820022e2d195c09b3028e021d810dc2c0716258b0d1566a14c70407223f81576091f46672333d0cd08cd2432c032cc196c0cb7032f019840d1c0d22069901a701a1c0ad642a802a981734abdd162aa254c555486a846ab235481aae0ddb03600376857d224fe1716863447ff822bc084885e605e7830a9166499c60b790a7304b5825b8241890c94669a19a919ac86580659832d8199c0cdf033d0342819dc0d1e0691833c81a4e2c25448b0ac601df60401440f21aa11aac8d5206ab837e80e1806c007110b0991fce8b4b327b2b1a1f9704004200a46fc3f1c94da0423010882e040ad645530b0201df6081e435423559098c0d5206ab827f81ad40d8606e50376c1bf406c006ed0388855682b1a556d10aa24a72bfa44b70483119a68cd6432c032d8199c0d0a068d0347c0cb40d1757c92bb60200a3bec103c86a846ab235481aae0d6a06c3037281bb60dfa0360037681e36a14d1e6705b602b912fe844f8ac492092232a0c688fff046f82a9c123c94a10585949882002249d171686344a638acd4101c88fe055d8247d199c8ccf4334233490cb00cb3065b032dc19a60674033b0198019b4069c06870271c08940ad6455302e69215409a3061524ad12d7e8c8a03220296c260224ba0800892745c5a18d1080408df055381241199c8ccf4334233490cb00cb3065b032dc0cc20cd3033a019d80d240cbb0330019f81a360680068702b59138e2b8705cd2ae34125c8896052d820a914fc8bb304c58292d19162c6e124e8494022b05c4116c40c3e16370b8b45e59299843b2b15820021005171685c6463521470568e8c37061d83cf91e4c971746ab835581b340db3070d86c20327a8f5645a5811c051060fe742482acd4199c8cd2432c032dc1a5c0d0e0a12a30880c242b5504072207c154e081e456b226ac157409be45cd226180c406f7e08028b8b441d02aec103c8ad6426402a98137c8b9a44cd026a817a48c531ed7213a0787a5c5d1aae0d5606cd01c083232906512ec84e2870fa5cc01aa45c760a380b4b109d29e88b6ac147109d432bd0cb48658065b0333819acaa0e0fbc857e12c6a9b550a7c0a7a3e7304004493a14f8264a86a043512351d0cb00cb6065d033380cb40cd702482aaf048fc31a916965bae15761f6442c50ad686570147055dcaaaa55e68d5703730ac111ad48d6b46a901aa80da80da304e7a29fc0a50165413c508ca422d024fd0a5009cf46d12368d1b4c8da746a901aa81ab406ae0376037ec1b140dde429b06b6036902329139e845a4e8106a846ab235481aae0d6a06c3037281bb60dfa03600376855c08f3e50a68f2693d122d2c556caadb4f978cd38493aaa0d199e8cb3066d0ab28170e8b5f02db024fd12a6092e42370251d111c08ca422d0f338493a2dcc5582092e4250024fd12ce05be0b6a0f1b84a984c75127e88a608bb88ca846f811b890cc932448fc1e39429a1e6a4a82273e1e6ca14d1e3d05c6463522e98186e0c3b07ab23c992daa8a3309671b08877d96d5877183b981dbe0766076723b3d2daa86a846ab235481aae0d6a06c3037281bb60dfa0360037681c441006429b06a246a3a1960196c0cba06670196819ae950215cc057e072926d5843f87ba843f8ef7827209e286eba1ab836742bfc15fc3eba24187cb614fc8c8a28810c6a436001bf820f48b5a05ad85c1953625c982d80aa4b2f810c6a424924ad51aee8d7a45bd035481aae064146bf1fad8b6025bd530bc46aa238e10da14fe8a3b4b0cc2278113640260cb00caf23fd0c6a552b22d6816b62a5914fca1709151ea88215260a8e151005c19529a2a38541241ea54a0171a09780a3709252a1b550ca355c17dc0bf2254105b61715092745c5a24b93f80888f0cf2217602aa4208c0840203a19a68cd6466ba1960196c0cba0339034d80cb40d2706a3aa3585fb94f98992830b9546230be1aaea86e1716955b4abd1a5082c02a1f8773a1f580ff00e6b076503c381ff60f8f07ff01f910b0027a20fa7aa0793ab86fe93d10a86d1aae06ea52e50e225415200d103d27f253d1040191c3e8e2246a90355c1ba407024f2b056e46e921ba91aa40d57070f840193ba435f950141b021dce87f8073583b281e1c0ffb07c783ff853d41f924f44a79a2b28865c4ac890de821504e2863522d6816b6078203fb03fbc0fc08b8642c0037e90dfc8d5206ab81aa00e00a78a0978058013d1028dc501c27744fa38355c0dd49e62195c298814eba391c0ea40f7207c381f180ed484bc521305c654e6a1748174c0734076383f1d1dcc8580025e293c94e2216001db48eae03be01ca01f2607e2025e290f82e3231a9537085fe03000398c0ec005ce063b01f891dc684bc5255040142e32a6a11536054e039303aa81f268ed7425e09dd11aae06ea0220056e88e38a67c45f4a6850978074803b303b690e34297820f529711483a9998493a41c408a828d60a4904369473c10050b8c8c6a548721ca10810040a0499024d852c81c6a0b8c8702070d869c13e40062e0a598c67863522d6816b60e5b03ae01e081f3c07f607f781f811dbe8580051d017051bf4a8f10dfd0d7e4360235481aae0dd206ab01c093cc410051036040e0469811a812740760076383ab90e908580051d0563c491c28e82af0158f022002fcc50008492449329ffc0ae08d5706fb81bf81c44114242e222dac25ca859c0320a1c311c34870e4f24832781aa406aa06ad035cc0db40dce035c0366c12268ac7447b22f7c09c2850214450bf315b70a3a0c9ea1c311c368d5206ab81aa00dfc1f4f05c5216d8c9dc1b511b548d520355037e81afe071041ef0a3a022002fcc4ffe0f2344f90643c32760c6752a40a195189e8d570e1506a04350a1a890cb00cb3065b0337c0ce40ce3032d0349c29249caa198ca12142390a3a51c7290b076d228e8fc147d1c3e40a15e52028ef303be21d990b000a3a0220154c88ba89cf947d81da81db485800fa387c81466428e851ca8f7742c001e2951e609f24abb28ed117d06e146e3235481aae06a80fa7a8008493a41c408a828d60a49052bc24de906f125d273c42c00110050b020d54e2c87f98452a1cd406ab81249124c8df206fb81bf8d50c1001124e8d274695232d819740cd6032e024b920de203a0ed40ee303b303b690b00a15e124e8b8b431a2a2a417348bc605e3818591a6c8d37469d234ed0cb00cb3065b832e819a60cef03500352c19ec06810665831cd117c971c053f2326d0a4804ae125d04004493a18d10d248d27434a21960196c0cb7065f83318199c067a067f833580d440cf3045fa22f918e6971c053f21490125c889744ab955485c5a2d4c0b50287a544184f20173487d845e3011c00c2c91f4092106924693a34a90cb00cb6065d0333819ac065c4a8106344c4024cbd279086924693a1960196c0cbf0663033fc1a340d1f069b01a88117e86164639a326814fc852433cb06c0037f02e290b8885b6049fa64ec12c60c6742492313d0d7886aa1c2709f21e3527a34fe50c6a431d02dac3ffc2e1a080285c646bd036581b340702070d881313484849245d3a319d13de05e00270a2148143e26ca18d49670421e01aa11aac8d5b5265835481aae06ae06b7835dc1bf4070c07110381818ce8c664320a836416d60b864ea4a24bc12c608f61247078607ff8a0581f5613c8078703fec1f1e0ff747ff01f911dce8fbb451b816000880280e4fe50fab07ff84f201fee8ee742d50fbb84dfa27c83ba42a48200c8e1f4711235481aae0dd24e9705c6463521890188c4d5a0d8006fe0fa70b8a83751f4985b382aac17148ae2497d86fe8abc07d251aae06c0037f0171116f40b7b41bf05800fa389dd14f440d570375279586352319d18cc8c4625c30c6a45bd02dec0c82893f4623171882e3231a94fa40c67463321890188c0ba749ad01c010e028d520355037e81c2e1938170d05c64386238691aa406aa06f101c001bcc0b0e05d3a18900ab02c8e0d508d5646ada6ab11aa40d57035701c301c440e0641bb27ad27910b671041a23a828e09e350d508d52070901c30189e319e16ce0aab16470c6a465581950320c48c4349410010920891f5294a20fc2d02334e168e05a21f6512841235278d46ab249b11aae06c0071107e0c8a14105847942aac2bb268ee0a347f820b8ca78d0ded010050b8c8ae242b821558155c1f75174f1afe127f274808031f4f42c0035591aae9dd20d80853e124e8ad3434323439196c0cb7033203348117e849042508518d0b8ca0bf062d83e5d174e847006250f46836001bf81c4420f62285040143f528355452a1c590ff30355c09248926435b037c80dfc1a8e0eaaa1208109c1ab4127f0b0610171ee5863521bf81c4458f215d689460b65103b46ab81ba93a5c249d19a6866a432c032cc198c0cce0331022f94dd8247e427059fe18ae2e9e16c6191a10e6087b103d06581a5f08aa4d3b24cb2ce10d57417f098f029326f58294093f8316064190179185825e053e0fb2c37e90dfc8d5206ab835f81af496ee21ce2e1a08008927445f222fd089008922b0309274838843bc45fc2c183a049c704dbc7c78136ca70f136f0b06423f06a846ab2356d1aa40d57035701c301c440e064e29040045c5a22fd3daa1dc10fe8a208c171c263a3e401a794633a834c41b293b60800891f424821088104c203a1ffe0eef07b709b543e041f281df49b66080285c646ab036680e0419194832826fd135c09af040f22e9d105604160625112884d5014c00a9486e146e3235481aae070006cd107b84ab845883bb223fc123e9a2a48d70cce86bf21b010d848d5206ab81ab80e1807020389223a8200a17194d2c26a2103d26d524cb121c1a6d0d77036125bb83de26cf84f90f138ad40db28657087f149965b561d5e9b3209ec04343f25242512e2a215c1ef426c6427d14ca83a0225e80eb02294134c23f4c0802a6ae4206020681114088b049f0398c08c88d6a435b235481aae0700070f8386c200c223a1cd707e6134e03e580fd0243b13538edb82d420ae8904a8a4913d407ea42d4259484d5822cc401684e245e989e784e3971083f403e580fd48efb4ceb266547cb2694826402268275499b81df6269003f426768635218f81ffc8cae05ab064f50e188e1a470da38791aa406aa06ab81ab80d500d7e035c01be01b8c06fe035f06a38124c9c4e4d860252847b41fa9195c0b56106aa71643fcc1cd412ac23fd8200a10301114088b073181cd01cd68cae05ab253a8200a99050818081a04450222c127c0e63039a01c691cac84644904a219815440d6a435b232bd0cb4865c46a90355c0cb00cb6065d0387c197e0d0a0689834481a54260c0803039ad0e588b4b38b90edb4904a2198195e865a432e28a490cb00cb6065d027a814f40a76065f833381a140d130689034a81f2c262243c101e101e160f0e477f232b81544260c03c022d2d2ca41fa04c380fd303f5232b84ab096524c22261607efa9829150c0a8b4bf10cae13032980d4c188aa24c170ffe47ef22d2c15440fe753020ad287eba5b5855102b494c0807ea45a581fc1266c97ec5c5c2e2d1e6e0f3f43cd22d2c499a8aa2056922ae815c623fa17350fd312fa03cfd4bdc1e6a4bde0fdf47eb81e39195c87f20fd48cae05a5815290dc28dc646e3a35481aae0d5a035401c001b3410650c8ca13893e0c1f0b12ec81e511e6c9f0f1e550401501c85c683c521719183c098f0274230394b9a8bbb0366242e0d84430783c72303a183c09e244f32135860d413201134273e492a84f404f5029e814f605360539029d84980243b4b750b524247229403f5296c916ac05a84b6921fc0f1d0fca52c68edb83ac095601ca60fd312c783e584b2a073a4739a3a281cf40e7211faa717138b21cd40ff302b8d1aae06884689237c80dfc0658065b034280cb4220a11b30e6f83f4096451de61c594abb0efb11580f1b87cb03bed2c242a880ad88d0a468721960196e0caf066983349277495d80e748e734745039e847ea8ae34344234490cb00cb60685019684414909a0b8c8c6a4b6aa1aa11aac8d5b46a90355c0d5c06e10386038881c0c255d12b1217f817fc0600079da9514791c419449960c664633a9568799c31a90a4005210a9520d912768f1b863522d6816b60e5b03c103e780fec0fef074322e191bf486fe46a90355c0d5016d538b9098f02931b0f8b3c046483690806d0a50044e13a70d570da5091f529484908200a1249124c9a8e41b5046448ac1c5c84d51fb787efa247d0920846c1292894a41eae898f029305aad2db296d54299046906ab41001124e88db046f12198493a12800a500b6a0227024b912a488fa06c3a1ed90d5405300371054a82da031182ca431a9087c136b50168365d1b348d5206ab835f84048a01b449fa1938dcd41c0820ca82fe087c1c0f124720d54e6a07f991ff487f12daa86a846a9a35591aa406aa06ab836880dc20e0a0386038981bec0d9f071108bb50a949bfb0e7d9ae19261891f83600367c1b560dc606f9037dc0dfc0708126fa9384127e853232c5092f02941ee7863528015170c863a05330828c5b9431a92e740c5f4533032780a948b8642941e42831602de859dc3b3d43f83b3a1e6ca1fc1e3d0d56499ca36082002249d11fc48562426203a0de005843edb04004493a926824841001124e84bc04bd02a4c151c0e6e074501d181cf40e86071781cf81ce40e6f483d235f90d8086c246a90355c0d5c070c038101c4849308d0a468721960196e0e8e46578334c19a4223a048fa12410e82846e0a3b121982b622a8845b83a3a08008b8b514909211264a86a0435121960196c0d0a0693815b115ae8aa302a902e690abc203a08008b8b431a288dc0ad88ad7455102a8c0aa4080e4210821181576055e05cd21a491a4c8d27432c032cc196c0d36033701a6819ac0c2f46172301c24c20c174a6f832581934064c03ac09110489684bc04bd02a4c1cde8e8a03a3039e81d0c0e2f074721d050e84a35a4515828b820f485a4073ba39d918bc7fba1ca62440465703fec1ffc07f807c7a43c8513828dc0a38235a1dcf0f7a03f401f981fa690e648728cae0fd50d562dab0efb07cb090340fd489275214a29dc12be092e425001d01485685a805a58fd688c2a5eed05c48d683100228412058e6f8200213d8452410be120d088dc4678856c456ba15480842203a0a7c132543502351d0cb00cba06630342819ae08bf456ba22480890444e45b623530e8120d546ab81b001b8c0df2037f0388846cc9cd451b00215c0e828aa20ad91c5906ab837c80dfc8d9a124e8c06081f243e9128c224e124e8b8b431a23ffc47580e6f51e9815b115aea20a4551832bd1964865a432e2534d0cb00cb3065b032e81a6c0d23035301a881a540b9a455d02f2c179c06144603831cd1936895a16ef04004493a34291a168d0e432c032cc196e0caf066981a280d200cd2048fa124108d823b50407211f808f80e774497214c011b6046e073b21d051896098f0293127c820023ffc0aa4147604110236815d68aea460385b2820022e2d0b8c863445ab083551aae06c006e3037c80dfc0e2211b321aa11aa68d5b51b0035480d5406ae03a0a365c0e180e17070302a8820ca056c46332319d1a148d0b431405ce80c3c20d9032c032cc1cee87424657819f00d2406a00345034ac1a94236d040728dc4173485e2062fa2e9d192c0c4a0639a39d9180e6c8608008c06087d2208c5db42e2d0902050c44cd01348137ea016173504014b3808a543c7404924d471f7783542356d1aa406ae03860381911d418d1441492091126a81d8180e19f618e704f607578472845f2233c442b810d01db68a371199a1fa908028b56114a8249939a81fe6046986c303c741fc903d8214507a5c8bb925708cd3466b21960196c0d0a069b0349cdfac215c086810be4657a32c90cb499e1432c032cc196c0cc6067f834781a46069a066b04ae008bc8edb43f52100516ac2295118d2234c4934249d0c688c6a45ab08a5441aa89264249278e839a81fe60e2c8355c11ee093f4d5201bf812a6096204b1824b90a948b8642510324c14fc9aef464d018a01f968c174b7f82ae8599414f8264a86a0435121960196c0cc6032d042f845f41c301c0c853a425c22fa0b8c86a846ada35480d5c070c070304194174e8c66462b8316c2da8a00542991e49863522d9d063488e83a0c16084594853c029f04c950d4086a2432c032d81a14065a0894a3abc0eb007ea510508a6076dc8a6522528eaf03ac08abc452822b9453b08a480fd4a2844515828b8241207b047a5a88902b643c6d0fd4a284512488ac113d410da086f04831105487f0799c34291a1ca237432c032dc13d40a7a029b029d819a60cd20799a3c6d452807ea4493a87f110ae043e076da86ac24a81242452e44a614748a0e45280758450f0b56381f051c0fd5210d452119ee4603a28d85c5a840c41d42e6a0c68865a4eab26785196c0c13340b2210111b889cc1db68401421f01fa916ac20d54ff307164381e1cd40f1d012491aae093f46f901bf8090485421d5e224903f5289641e369adb1131a16a016960fca47e5a2a88284a8ad24904a2ae8eab47f9838b21c5c4e6a0355c1b1c0d9f06d581c201c448956145c0a2b07a5a88a83d848935180e0f1b50ae03ccd3c8290de103b220a8617a67b81a6c925c441508570b6aa15b10d508d5646ada2a881aa40d57035703f290e180e22070301fa90b50106541b920d318cd0b8b431a234290d0c99d0432c032d80d2406a0034e030bd180c0c073383222402b62215c10cc085e09379a008551015481f9485a806258885d2daa86a846ada35480d5c070c07031072910883f2d4426909e3401040049049e36862f1a1584f5029e80a6c0a72053b0880c3f5410012412056c456ba2a8c0aa4123b101d0f33475783c6d43f8843e076da86ad0f14862535b62168022d014c808c8a1f146ab836680e04215d42dd0d8e06cf836ac1b8c07080711085710a9486a846ada27381aa406ae06cb83818c8cc249d0c6888570b6aa231808c406a846a9a35591aa406aa06ab836181b4406e1070501b181b540e0f03600367c1c4421b5049fa14c832c404b442a525b5111ee0526064b0247d1e968cce4667a196019660cd3035003368125c8c73446d82d8c4a3c249d0940052804972152919a69bfb032c02549199c5b26124e863446352254c09282189442b85b550d508d5646a90355c0dc206c00711024fd0a50054a4533081f10c8288fa03210247d199c865803500824118e68b7302dd0801516963f2e3b7424fe35b62168049fa14a0089c04644459885b91aae06c406cf81b481b8c07060711081c137ca854a43542735109901bfc0dfd835480b500b5606b795c78200a35581b340702040f21320c8cc17191afc86c046a90355c1b2e070208328646509c489922bf710652c07040150a0229980a948528049fa116832c404b442322801c09cc47ca351c207a37b224fe20ca837a113e08ca422d015c8127e852802db0254917148af742bd2302c163c2ada18d486414b6a229480a642070127f1adb2c8709f20e3905c64fd022fc80bc22b8a1aae11854497882b5017c301c3fb031ce198c86644665a4dc90cb00cb6065d01a480d0c0d3b33df08ff123f1fda124d0a3a3ebf0658035013258f99855e03e9440ba198c86644665a1960196c0cba0349033981a76560208028e224b982355c10ee086f24790b8b5083830bd24c8869c42ed12a485c5a1760176415d40ad90b8b507fa2f2c0bcc457217168c2e4ce801a7115ae8cb602f411ab844d081e85c527e0c2e241005086c043a103d0846101d0a32051b07a08e7022f5c18965b4219cc12a523cf04004349234a90cb00cba0339034280cb809b6456ba6b28a61c80bc49fc319941b2319e18cca0d318cf04743eef05c64635218b018b67c5e1aac167038b905c6463521890188c0ba7462b86418200a20e8348e081e430b213200c0213aa170c8b7b05bd024fd0c829661062311ac82e321c081c360c664633a316c833423f8f87453a42daa82ba124e86924693a1960196c0cff066b04830938c717481dc55e03e928d5706e3037dc0dfc114242e2212a016f47b9e0a50152a3b24852809c91a060c2d073e45830f92838621c391aa40d5a0380208186a90365c1b940dd204e322b7d09902ade40f44f22124e8cd3066d824b911f4257e18d49c5902a52294c0c828e1f4ff20e22847b9f8e88740b8a8317051286cd8419440a299194f8584e283d8214c0799c34a929208cba032e1209853d0483119ac9ffa465b0349c9e441005089c81521936a06b491a0d4b82002249d193686a646a72353d19660cb6065d032c80cd40678067d83378125c88fa04afa143112349fba4210027d911bc203a37ca846442641678838626b65025418d10c9808ae12bf0d9a3fb704701635040142e3231a90e18870e46a9035681b7c0700070f8366c0c8284e244e32294c0a94853444d581358f83c11c0168e0b1a4248259c868dc23e848fc2d1c7e5455b073dc59b06354617896bc27a809ec0eea43ba24dad1ce48528022706f9c6cd430780d800dab0384024fd1834053213c70c4602da0b238360036ac127e8532022d09e68603026185db41c311c3c8d52035701aa01afc06be358d0d5b496a0ba782e3236680e041707137d1adb044d04648fda214c8b6a46b6c23242e2d3e3c09b64ffe994b84b18b7e8200226d9254a7cea19a69fc7432c03018b36c31a90d8086c246ab81ab8227e87123b8504fa0e810c6a46bf21b091aa406ae038601c483b8418ca1afc86c046a90355cfeec1600fafc41e049fc6c3049343c6913dc3cca1b2e070c03811c068c9b811d049fc332d2a028cba0609834ec617427bc09f41cea08009a504aca0588826a47db51aae0d7a070d9f708e0787ea424942e2d19a68cd6432c032d81a6c0d27329b0400445fa11791076116213de3cce0970246a14b4285a1aae0d562ce105300a210d7a03751f74863521b000dfc0e22049fa4af85c34354838644ad522848b7b05b7093f848304690d19433880cf809a614270592459b09238573058484f90e968200a17191aac0d9a037501c08174e95d345f7015c10ac00bdf040f220dc270c3a3d3f1c9f8c429e1f53848da29dc48f433390cd08cd2432c032d8196e0692034e03438dfac7cf463541100fafc100535261a704d3c8355c092489264360011d011d6093f4241081e82b0081e8fa782499092484743d9d0926423a194a8f900c67863521b000dfc0e2208a1217110b680b6a3e771f4f3ebf063447ff81661165c8c970b79158f0abc07d25124c849246ab81b000dfc114242e22129812c624fe0a7c13254350248d0b98c7d30200c17110b6c4a3610e4087a103d0d5703810386cf94431a90e00870246a90355c1bf406c00711045090b8885b605b58451449fc2678407418d118e40e5f03af04aa926b64832080294f80437821dc40f41960199c1322292b098702620203909a02e6a0b8c9f200d382319d0ae08ae242f702efc5d3c52d42e3411c024741001085c0432101d05c64635218b818b40ba7431106418493a3dcc1d560e4e125d07a447af211c0b93c237c407412e023fc247e080285c644d7826b835ee2e9e0b8c899302651e3b8c9d846151aae0d5606bd024990924994a0f7626f253dee9640324f0c6a449fa35f91afe8d520355037e81bec05c4459d032785bf415292bd45b2a1cfc857e1cff105d08031e490a9504e60a950b060d38a4b5d33908d5706ab035e82c9697da06b5257a88c3417191b3407020b3fa75bcb83c100134a0959404cf14fc82ae059883f222bf87474100511d61937040f224fd10a60d7e42b7235480b205c7a18d48b722cbd1eb118d50c6a4f57a79983c88093f46bf235fd0d848d52035501ab80dc20dfa06fb01c480a948a660f24963c82e3231a9183c1e8c44b18258809601e954f3502e191bf48dfb46a901aa80d500d9e036a038381b7416400272027890a5489e645ed818e860d4171918d48c1e02a526d590dc2863a06a903678bc841005183c093f46bf235fd0d828d520355035681b2e06e106f7837e81ace06ba06d5036fc1bec0e0f0368013903cde054a4298029981226884e0deaa75bc60d431a914fe1e420ec924c445c34793d3c84964048128def8635211d83cbc99374f2b2355c19260dbb0a55093f46bf235fd1aa406aa036e037e81bec795212c61a0b326f0c6a423b014a90c7405b426a50c6a4649879090a548df3435706de8d4a0c6a8299065880a949e42170d1b5642da1b628d420c6a85c5a18d118e6996945c7075ec799c72785d3c24bcedd41719176e0bbe138d15fa101d05800f1121c010e0287024703235480d540d570357035dc0dc20def06fd037d80d800d5b049326a84249477fd1aee86bc46bd235ed0d7c9a9346a901aa81aae0d5a035701be81c3e0d8706e5837180dfc0dd6070f078280a949dd144731e068635212a014a612e1170d0c6a42530252c170c9ae1464f075b8d7f41719124c849244730129808e8094b0e4102e9d17d61dee46a9037281ba4070c055b86ff46334100518d486a806bf01be83548081e44290214c3bc00b8645bf21940193c70c21bf686fe43550355c1b9606ea055b8adf820022e2d2e28159605cd226d9136e84d02e25040142e3231a914fe0c9f0320a6ffc174e9ce042f702fac188c0c8f056fa70004a94311c320c2e2d3a809a504aca01340136e84c417350c6a4e9ca252c09500a4e02940294c124c8d77435e235e91af686be46a901aa81aae0d5a0357037880e000e1f06c38372c1bcc0e13037f0366c1c3c06414ecaa31a93b2e8b86464f06a4c3f543ffc3c84160423343ffc3b2296610f21195c08030fff0587076303c842efc1774319e18d49bbd45c3232783b0a07ea4c8e85c68e031d78879d24f803a2410050b04046442ad2203c45bc327c320c11404a9418d118e692612d5b047432b30e1f4d36a354812140d7709250c1e0451011382c24135881e4171918b61c3e0eb08ba7838021c091c0c8d5206ab81ab81aee06c006ad9ac68311071e8319475483a961d470ea2a756023ba754239b872660e5485a11caf150b17170401440f26978e2a41fb90b423f9a1e6c85a10f350fbe42d08fbf8659866287bda16847bf41aa13628354e1fc685a11fb5074142d0874283e423e5d0b423e6a0800959404072261c4dbc3aad1d6485a10eb507ea4e9512658473024990d7c86ae070f02398124c8d7746bda35481ab4070006cd9c068200a73d5101e08e60493235dd0d788d7a435f235480d540d570357035980df40700070f8361c1c4e06b606e301bc00dfc0e1e02a526f453a068c6a431d071ad18ae0a660d70a6a4c129e05b60e82222dc232430782c24171918d4864145b70254925a61cfb0e7c8ba783110434c32546bf918b61a9326890c47141f0c6a4e41073b50c741c6b462b86ead11ce704239329cb946352738d2066890b06ab837dc0dfc0e2226bd1cc80e6722db8e6f444ec2e34439c35447359121410e502fb07279170c8d5a037e0b7e8200a20790d508d5b46a901ab81b2e070c389f0c6a4e15a190508e80e1f4d14092686352239c124c8d77435e235480d5406d6070f836c813f406414623850683472196068d4100518d4849246bba35e90d7c8d5206ab81ab80d500de2037a01be81c3e06fe070f020790c828b6e05c322df918b61ca04319231182c34316c0ac22cfa080286ac06cd8207909b0138a0b8c8ba74e1021c010e028702470322db81aa406aa06ab81ab81aee0dfa06fb01b001ab609264d93849285c5a2e581f6c963a0e8905c645cd871ac3840862205b7071e8366a18ca387c10d3032524d441c4c8e27438a235480d540d5706bf038580d781b0e0e2009268635218e8367c8c9f064f015291b8c86e446ab81ab81af40dff0493212985c34355c1b3407023883054a4370a37191aa40d5703801c4283542356d1aa406ae06cb83818e03410050e188e1b470f235481aae06ae035401ad80d7c081e48d2846486cd0386ce03412493548317e0802870c470f235480d5c06a8070b01af8103c849244850121062fc35681b36138a17d60c6642f821c311aa4381e0b8c8c6a4320a70811c3e8e2245cd835481aae0e122bd7084e08c904014635219051c3e87104711235480d540d5706bb8385c1aac10330d2121249348c317e124c8d7746bda1af91aa40d5a035701c001b360e1e02e32419434360c66427122f785d3c20cc55bc188817de319e0bdc2b7e13be272a18d48b6e0320a299813941bf41e1f19ef185f05c6460f02db8129e1bee4add09cf863522db8129e064144e9a29984e5416003ef4355cdf2c13d83a041ad80da40dc602322273d13be152a176c8500434b232dc67bc57a8dddc2fc8947c31a90dfc0e2208a28b868200a121010a404f20a690c6a46bba35e920da8d5206ab832881c3e59ae08029bbd08c2a64ec1aae0d7206bd06dbd124c9b1f04078652847b4252c095056e218d4893f48c2a64ec1afc91a006ab818c91aa40d7a06f7837e8124c8b8a464782c885b946e7d1aae1ae1425302da8124c86bc435f21aa80d5c0e13070f174d86bd01c281c3609264d880632863526e4c36881b6243192323c2e946d1e14fe1b064635212c012c61b8a43240324c341818ca183c1b7846ab835c81af40e1b0493218c9140e08f6459102e191bf48d52036a038382dcc89e218370c6a460f036ac0e100e22038b027880c828c1b1947040142e3231a91aac0d7a03850386c3484881e4493218c91736064835871b5a46ab835e80924896204b1815292bc42e1a1b8c06fe02a52259c5c344534368e8d5706bd064dc0924896202a521b890dc886aa035701be01bfe0b72170d0c6a46e303888b664386d1c3c8d570357037180d7c644234849ab306ab82499094c6b8618d48641470fa6c5038841c311c368e1e46a90355c0d5c06a806bf01be80dfc06be049321249094c1aa426a50c2e4ce8067842c5a90be28ef0c3f2e230b620c8d09264503818c90e188d520354035f82c8024fe16f6059e42c70b8686a901aa81bf40df626a50474189f191809d109264d8504928b200239c49fc6a94819c32b87ff4263c0a4c282e09248d7b46ad0366c9b5c14983c84355c1b8c0e2225810c6a431d135d887385c4848301210d5141498131e282a132c207a08009a504aca01458117e84da4411898e8d6ba6bb03576124a080288520241024fd094c094b0d70a355c1b340702083284e28635237180dfc0e2202a5245385c3435a92f6c8d52038010658200a171934bc0c664319217700bec10654d5601c01103c8d5207091ac382002219c0ad88414136f09264d52049282fb0c668475823a8627c1005127e8913447301ae92f12207a1aee86be46a901ab80e000e1e08328c6684a5046482e3235dd0d7c8d52035701c001c3c68fe0b8c86a846ada35480d5c070c07031a3f84831a5f8200a2428d30c697c40f4100518d49a7a42c006a38103c84820485024fd094c094b05c32152919442dfa0d7c9a83435702fac1c3c319a18d489264249223ac11cc093f44b10258c0a948b8646498b7282e3235dd0d7c8d52035701c001c3c0ba745f78c668ac79a4582e321aa11ab68d52035701c301c0c14b518cd0b0620770e1b0d2122fac633410051c3e8e224389235481aae06ae06bb835580d840926424922079120e08e6127f0401438621c391c3c8d5206ad01ab80d50070006cd81af8103c9919420d09268aca09b68493a292820468c3f0509014b013fe88e2125d0454182f090a103d092648a1212988c2c17190e040e1b05d3a31990bb818ca1aa41c0216ce0aab05c5237e91bf68d52035501bb00ddc48ba0b8c8d9a03810386c3436106505d3a18b86334286914d6285e1aa435de0a6009aa081ca355c1b3e0dab06e3027890a9484e44294040808f8417193232906502f00c67821a012e048dc312c0c64910b4387217e009940d5a341b0a2b14270d9b138d0e1b48a30b8687ff82d980b182aaa192c31ce180e31ce0d4431ce080092b80b16a104845fc3c6d1df607e807e983ccd1e9699c50f61063446430191058dc1a810d448658065b034281a6c0d270ce20c2e8657a19690cb00cb6069b05534617c4ae0117e99e40a2008978493a251809422c6e195e99d40cb504004493a3ffc2b0a880e424a01284107e05bc02c622cc8585c1960196c0d36035119ca868521a190cb00cb6035001a70264a30ba09005b36205c91a209250c6b0c090530337f0b8b42b624fb456bc2e69182631ce0a4c098f2d2504004493a2e2d0c6884b8021a065d42c5a0c2f461726674330e86580657833f80d2406a00a0022039092819a042ec048ec17348ad7460981a1918e68a5f2ca7040048f1a20fc8fdc2e2d3324056c456ba17601796123b0cbea54440cb0068215550d0a4343234390cb00cb6065b832bc2800866406690554c45fc249d197e0cc6066703428117e849042b62128415ce225e08008b8b465781a48101c8b9a423f017608fdc49640ad88d0a434321960196c14004332106f82e3231a917fc060009e50b8b435021a890cb00cb6069b0349c8c4c1719183c05be04b305b5009c85b2213cc89e3442788b68200a1719164c859245df8654012a488330577055a863521920149c313a17348c13185d099f17351937049fa35f90d848d520357037e80e240b8a42e2262fc63542d9c1564164a0b8c993118d5070c4c97918684d78ba7864f0c5f8200a35581af4049244932120882d430dc0c3818ca1c368e1e46ab81ab80dfc06be02e22258c24941005230a8d5706b9035e81b3407020493223d9083464660c648c6642ee0c4f8c028c73883289c686d12368d1aa406aa06bf01af00dc4093f4aed849282940641c13a68da3435501af01bf6103d124d094a04a782499171491461af518fc428e028dc773c31a90c740b6e260105c64635263bc31b28c37030e03b991ffc8cae05ab040b90c648d571c3705c645d102e8c1ff68ee3465702d58205c8d5706ab035e8092489264b25a61781ad48d6e46a9035681afc0dfe0aea893f8635261a430de18bb476ba1f590f988cae0c40040ed2e9012d746ab811d01af40e1b0b6f81249119684b0049fa35f91aa40dfa05c5217110b680b220320a3278319462b1195c10064773a3f7d1c3e8e2245a9035481aae12d746b5035dc1aac164b092518a00773a3c9d1fbe8b52081da4b5d1aae185e06ab035e82fb4604a3100103b46ab835581af40d9a0c4983b390f1c92d74249211d02dbe592e08029889429405f00119684664adc82738103c884f137d187e42270617808cc92d706b5a1db90d540b6a2cc505a805ab076e8c3801db90b5016df097c85b841196854a4259024fd1afc95b646a905c0c94642d58c09410050b8c84c0077f21d9916a44482080285c645878601c30c084c0078721d9916ac44821db68f9630bb094a2e0b18490793a32b816ac103b497c84b5d1aae054a46ab035e80924964b44b1035a91adc8d5206ad035f81bfc57220802983948032387d1c44871246a90355c0d5c0d6a06ab01b08119684664adc81138804c31a93040892f0227011991ad48d6b46b7235480d540d5a06cf01be81c3e0da307058371c1bfc054a4c12218e8b2d431a9303c064144e515c48c0922d583f5431a92e6011572f410c6a46b5235b91aa40d5a06bf0387c1b8e16cc127f103b496ba57a81aae093f4ad3835e81afc849246a9035a8b25c2a2c30081faa180e30be2fac8b4b081da5d202dc60d5706b9035e81bc60deb0bf785fd81dae05862fd10401496ba5f6912960813078ba149847b410051024077443b3214a00a4c08f625af0401463525f681d9c8a5202940190522d2062c05bd0232d2b72059e4427081e896ba1249129617c02c970401476da2d58207692f90ba404b5d1aae094b06b9035d81af40e1b024925f001196846642580213808300913497788f68635235b922d28d5a064991a686ab81c08832c302c5d3c1aa01afc4026080285c646b521ad91aa40d57035401c001b3404e244e32264809900ba7426c081e86ab0366809c489c644d5966a8919846682bf07de8b3b8152928da8dc7445983568b834249d24180490448fa11b8125c88fb0b7d23f981fc64c9609c806d4070716c886fd24094b93437d92f1086aa1aa706fa46fb235480d540d6a06bf965085c5256402e2431a9183c0a7f064982e291bf48d52036a03838989431a90c828a6602a525da91bf68dfe4355035681b740d6e02952253823342e290b8884a802df174c85b582e291bf48dfe46a9035681afc0d6e0465a119908b4483a080285c6460f02a1819541006438825cc10d5404c00260817401b540e0f26250c4f0c651734127f0ac715bd0d5706cd136b870fa1c491aa406ae06b5037e80d8440ae18d48a6603270327813c685c4487386d48635214c018b45b46169e0b531fbf08ff0a190d7e42952354836e45bbc747c387d1c44871246a90355c0d5c0d6a06ab01b08b28423fc247437e91bfc8d5206ad035f81adc594215560b6715e70dfa171512101e1f092745350296814bc5c2a14a65b6e0d6c1656444f04668acb013104dbc261c407416c0323418d10cec06a00639a30580a5c13ba13ee092e446d89ff84c90ba786b708cb825305908233437e8b62c249d0c688a3f13ef092747ff816f112ac095e14fd09274255121a87ff8257d0b302dda2d808d6b48d521aa80b6c089e2cc504004493a233c08d0123a0b888b8a45bd94cd828c028cc3d0431a91c3e0e2a2ce7159f45bd926c88172488cb3dc35b922d28d5a02da11a685b7064a86ab96d082a525a490dc29025087e04018635237181c4416710a950dae06db813f0511414904974190514ce152a230c1b8608d8124213cc89e245ed8c1a82da0b8a88d0024fd0a6411942bc916b0080316b30c690d7e436021b051aa40d5706ad0365c1b440702036802728b58c19d80d4059162cf8171a11968466445992908350249746174171918d4852604c785a490a640a660298024fd1afc86c04361235481aae06ae06cb81b601b5c07020389047a813f4064145d3a1898505c17190a94927b0370a37191aa40d57036b01c001b3409be48f50271913540ba744fd01770505c1960198c22fa0b8c8d9a0381129e84c795e08200a232d2b7208b3103d0532022d015292bba232e194619061966333e14a419060802843c021c081e869b0c2f871104af88a14132040f41aa11aac8d5206ab81b84228484a80a950d8712a50c6a42540294c25e02e1a1aae1b0211cc207a099026fa16dc0b8745c5216985bf41ad80d804c4208b424fe196c0c8a03400a7e8200a232d08cc88b3022d12d08200a232d08cc884e020c081e832c067a8639a30588684227c233435b925362e2a08028492449321208810c19050b682e1a0c688c72072f81d7825548fda434e258b5196c0863055381a182b643dec9c6410011a6c869c469da1960196c0cba06578334c0d0c0ccb2bf30420117d0d36434e21960196c0caf034315fc8263050082409618895c08be87ff8216c15761425468521a190cb00cb60347034881a66069c06172305d0b780c5316650c6a46e301bf80a948c93170f09ab09c5069246952196019740d0a032e042f8a12c13585d3c2aec56bc2039217c12b8056ba108445f4100511968d6a46a901aa01b16081e424104b482b90af78627913f88c2a355c1af4049244b1825880b88854a46ffa1ab8372447a8138c95d609d10dc746ad0d6e84b1054a82bc041c82e322b892ba60bb7174f09630b89115a136f05c642b722f5857141aa11aac8d5206ab835dc1bf406c00493253ac5c54273d12a4898f08f505c64635230780c740ca205c3a253c0b6c09cf44e9a2ef860742268233424992344450a18d48d7e46bfa35480d5406e106fd036fc0a9485c4465105348ad409c6857f93dc86d1a1aa836641aa11aac8d5206ab835a80d8004664227093f86352355924d88d5705bd01b001c441142495f093f82002219ca78c100110b40862101d147c2925106525cb0d7746bd21af91aa40d57035701c001c3e06fe070f14ba82002249d195e0cd309d7080e85c5a5248136e93724617226d9176405e617350dd24375237591aa40d5706ad01c001c3e06fe038714ba847d014b0509c2bfc3e4410050b8c893f46bf21b011aa40d5706b781b601aac081e44bf8130826528a0b462588f28669a33590cb00cb603390349c292426de1044246a08008927483781284101c847e123506a2264b0ef745f99548835703818832c10050b8c897f026003bdd09c28b5306cba36691b368d5206ab835681c3e06fe08a121c38a7542e2d0c688baa02eb01859182c0c7345718322c81f42e2d0bc8269a198c8cca432c032dc0d40068109928a7e820022039134c8cb246598ce385c5a32bd0cb4865c432c032d819740672069b01a881a5409b7499282e69176430be08008b8b4a80822fd0890080e4657a19690cb88658065b032e81a6c06a2069504c948c4c2e2d198c9372432c030188ecc2039136e8823117f05fc185705c646ada53a50d5c0bef05f5838185d3c217c40741001101c886b4657a196065f4129849fc4b942e241aa11aac926c46a90355c0e180e220972914286bf235486e9453701ce689ee0e7504f804f98f0f8200211f811f4080e4864a32bd12dc5316195e865a432c032d8199c0cd62437093f45bd12be833909b684f90e738a58840084b701a49292086580237129f8423880e86352190516e48c5a0625816a031942d18168e3f5a0b8c8b5305c52171125ca8beb05f78ba786250ba78623932d865784acc4074334d19ac8658065b019c80cb409b6420022e2d099c10bb05cd24a9440742bfc7d7c10010c688fff047f02458101c8aa7056b21658162e8b1a46438b66848fa124111f64c7e171685f22679092743492349d0cb00cb6066703358a33410011716842e02190203924de865c42f902f9c19740d2a17351209482313c8865d0d2a85c5a18d117ee05fc0c2d0aa70ad908df0553932185c5a4f20264a056c456ba30bd0bb04f260a9486e146e3a35481ab412d306b7046684972483011f6247e0800892745c5a2a5c0a980a9a039203a981edc0ed643e423e69097004340569a34290d0c8658065b0334c0d1c06640497222f911f604ae165d09f20f190927466981a38125c895702570b2f8667247009e4410011ffe044802090208816cc2c6e17168fff047f02aec123e85bc029e02cc9185c8bca18ad0e5f03952395d21f28cc6433221960196c0692034304f209e6c10010ad88ad749e6a2a9c1576411e0800892745c5a12e028008658066301998199c0d0a069b046d5117e856c456ba10840824080e4864a197112ae0cba048da247d1a540472429e04f34154c0c2e45e590ce8493a2e2d195e0cd3034901a80125c932509f5a199119969372465b032e80d0c0d3b02b622b5d185c85d805e58b9a82002249d236a88bf44538255c101c84120411015b123ec246e21b410de0615a4998853c38cc1d1e11ca49b393c886632199119968658065b032e825060668069d8247d0a78185a1716856c456ba2a9815742e6a17168be605f18b9a82002249d171693ad079703cd91c76074c03cd22e690d248d27469524e010cb00cb6065d0237c198c0cd6032e02039117c88a7125d04004493a2e2d273c8a9702a601c901d4c0ad3468521a190cb00cb606698199084841001124e8b8b45cd21a491a4e8d2a432c032d819740cc60667033580cb810f90853a233c08d0246e1d64072a03cd247283a0c10d010cc085e039c039ec0e6c0e2e0937873a8493a1a491a4e8d2a432c032d819740cce066b01970125c920c0904823ec48dc331919968658065d01a801a764cea0ae415f2080285c644bf813004df41a491a4e8d2a432c032d819740cc6066b01970853c190516dc4d4a13e43c5e24ba334e0b8c8c6a462d018b80c828ba747112355c38142df85c3431a90d508d5646a90355c1c4c0e2224e706da09962317851142da816fe058616770c1e04a9211402c2435d81b6e051045112317824442f9c5cd44ae43ef44c94617c355c711431a922848b8a46ab837e9227e8d5206238387c320c2d5816a61db218b419061ae606da024405108200a171912fe04c214150634465310ab894286418237049082b6247d8248423f811be432612d608fb04afa336d0cdc865806598333819641209123f09aa13c50c1a13c7065016fd093f422d08cb86b5837ec11968966170f092743502351d0cb00cba03360335c125c920c0237094785bf0b8784c789cf844f057a881da15b91aae1baa16f64a860dc28dc74372235481ab406ae06bf035b81bfe40ae16f4190625d4054a494622878188e18ca18d48a4f05038190518b418ca18d48c6746332323c193c190618d488cb425a235b90b7c0d5a0320a371c149e152a124c91a2207704ca174f06ae1c0d04014354035f8103c844c127f06a846a906d882e32232d1ad486b646a90355c0d600dce06cd0215909c48bd60ac5054a4531864185b70641822d014c0127e8a4e0a950afe0e81092744b7812d8497441b424944aac2004100117168634433b01a48173490aa05fd848c827742e2d0c688bf702fe0c2a858b0b0a84c509b784dba32d8673447a85d3c2da849fc1c085d3c33382484271923d40bf2174f0d5a1bfd05b6235505e824410401470fa38891aa40d5706b50355808cc889b103d0bee174f05c445bd893f86352298814c6093f4320a1b090d5c1c4a1aa4387e107e203a124e8cd3033b01a48125c90aa052d92168507a1b611b648d520355035f81c3e06e2083d1221832506418917846684972296c53f4100121bc203a0d8041ea0d508d5646a90355c1bf40e2220cf11ed1a770fff1f9d056c48c68c2f822b04ec831a23058215490ea18e706581a6d06580669920c8906049082002209c0824049048d888bf8250892e820021241123c8a6e041f89de855d823f815ac8b2e48258d0a8200a45091aae0d56040f2226c08cc8d6a46b7235481ab40e1f06ff114086ab081e820022e2d0abc084605cd2247d0d248658199d11140d6d042013b50658034c060486a90d6a82b90af38635235f90d848d520357038980e2410060320a2dac3254355c6ab4275c4db440182a54249d13b689da44ad8456832c0caf8906091f82560a7e8407211f0497419603504255c2774203911f608da125d0c73465d0d47844f835a82334227849fc32cc68f4249d12dc096b125d0400442f0219840743058639c152923d491dc04c981320295417190bbc47ce0800842c0218080e825c02bfc0868091f42b623349196e343a236c1a72177e192a103c885213c509be44f12272c272432e8665c302c132e274a0b8c89c645eb89be82002196819cc10bb101d0aff021a046d5236015b213d404f60e750aff23950c6a45b58324857d41a485cd41719239e0ba7426b026f909c484c805e9813904f1c171915660996057b22edc4e34423c213c10a746632332d0cb00cba034901a801a76433e0cb01a4a0800865a03340203911fc247a0970043408daa46c4248432d8334412e008680aff117d08be48d786688343232d83324196033e42f78270c1818325433984db435b922d28d5a05b5837f85c5421382494355c0d8024fe1aae35ea1096232e18d48d7e4361235480d5c06e106fd01c480a948b8a42e222dac8a74259c229a854a45b581b91171486ae1bff069c465b0686840f222c88c3c2e69180c30be10dc232e209024fe18d486c006e301bf81c441142449fa171112ce05be02a52324c320c3c8d113e1f8a089c089e1e3510b91b47115e0233235a91adc8d5206ad035f81bfc45121aae0dc60a9511570a950c6a46b5235b91aa40d5a06bf0387c1bfc093f4320a16f82e241005109443ee15ae89b64687a32e8673c355c35b42998320c10050b8c8a9b054f03e4d0b6c0b8a4878057a865106418635216f812ce064142a52387d1aa41b861aae1bfa0b7c1906127e89660b8906fe0711040185c5417190e040e1b05d3a18c90bd4319e0b8c8c6a42ff018001e468f3b47a9a1ed11354098f0293014c009d489e346d12354836a416083ef4283d0db08db346a90355c1b3c06d204e509cf8200a171912fe0e3703a503bcc0f040766427d010f8207689be46ab8d9a82002249d101c892e4210812d845f4295c1456285a18bc06324200a17190e18870e46a9035680d50070006cd82e9d20ca09af0271221b810ec207a15462bae0800892744438111045dc1001117e88be444303be8877442e43774224849743f4821b410de075790a78693a32d83514387d1aa437ea098c27fa08028dfa482ca35480870043c216f06420c830b8b431a232bd21ac427a171686344669a423d0cb00bf702fe102482e322edc1776319e0a5c276a20c042da17168b9a455fa41786934299c25a41001200a249e198c8ccb432c032e80d2406a0069d841801fa442f20800885b20990efa216d099b136d0b8643550dfb83550db28354081e85c5a18d1216085fc085524188639c2e2d0c688c2b461722fdc194e31ce1716863442fe107f82002249d2126080e422a0216c117c907104b7892e85c5a18d1195e865a432e21960196c0cba069b01a881a544212124e88630837841c449742e2d0c688cd3466b2335d0cb00cb6065d034d81a4e0d470830031cd194e10620617218285cd4249d1ffe07c0125d1065137f097304bb093f86bf21b011aa40d57038601c0820ca319e096c08aa117d096f044788bf86bba35e91aa40d57070f81bf8200c17120c482e9e0b8c85f802fb0ba7865381808617c3298182c30ba19661a12092489264485023ac40f417191bf486fe46a90355c0d50070006bd03668174e892642fb041102714218c407419603474271c4ed435a91aa435fa101c8d2a465d065c8200a171909b00bd7040f210684e3430182ba412985c542fb827143888200c40ba08028d7a06cd040cd124c841a137d040146ab035e8103c8484092506b6036001bf808cc88cb42e222e2912cc094f127f0d520d510d3618570a4a028a0a7e8475081e86cba366d1aa40d5a06bf035ec127e89060925040142e32264c09940ba7438021c091c0c8d5206ab81ab81ad406c006ad8232d127e88b2103d09c709d9100418d51002101d0caa032b0641832d232d819ac24ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19651 23746 == pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19651 23746 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 78, 90, 113, 120, 155, 169, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b45 b56 b60 b77 b84 b96 b103
