import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 40134925950983) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004465157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 30238650327047) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866717090412655427718) (leaf 101715094462613)))))) (.fork (.fork (.fork (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 1812094987) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 26940786663461) (.fork (leaf 22542605918217) (leaf 26940786663433)))) (.fork (.fork (leaf 57727649128487) (.fork (leaf 26940786647049) (leaf 57727649128485))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128105521160329) (.fork (leaf 128154696961127348041973896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 130303739125901) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61026184060943) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (leaf 61026049810471) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131403384971407) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 132504104607919) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64325255864341))))) (.fork (.fork (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 131781917195878797998850196) (leaf 1499191))) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 65425170161715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (leaf 35738356211759)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))) (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 48933703852041) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 128107132035269) (.fork (leaf 128106595131529) (leaf 128107668971721)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 59929625468997)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306960629901))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106488855) (.fork (leaf 65426915254295) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 66526963769417) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 70925010280529))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 141303419363561)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 136905641205973))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 136905775440087) (.fork (leaf 140204310323415) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775456441) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8255332459)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358904001))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4292877) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276503) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4260159))) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4325721))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4227429))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4211047))) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4473257) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4522425) (.fork (leaf 4424133) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 117659824472116)) (.fork (leaf 12080341044) (leaf 14698315828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302)))))) (.fork (.fork (.fork (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39327498320) (leaf 39461732434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39730249820) (leaf 39864483934))) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046837))) (.fork (leaf 5046879) (.fork (leaf 5128759) (leaf 5128809)))) (.fork (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599))) (.fork (leaf 44162933309) (.fork (leaf 5456529) (leaf 44834103871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5472915) (.fork (leaf 5538459) (leaf 5554845))) (.fork (leaf 5620389) (.fork (leaf 5636775) (leaf 5702319)))) (.fork (.fork (leaf 5718705) (.fork (leaf 46981849669) (leaf 5784249))) (.fork (leaf 47653020231) (.fork (leaf 5817021) (leaf 47787254343))))) (.fork (.fork (.fork (leaf 5866179) (.fork (leaf 5898951) (leaf 5915337))) (.fork (leaf 48861127243) (.fork (leaf 5980881) (leaf 5997267)))) (.fork (.fork (leaf 49666531917) (.fork (leaf 6062811) (leaf 6079197))) (.fork (leaf 6144741) (.fork (leaf 50471936591) (leaf 6161127)))))) (.fork (.fork (.fork (.fork (leaf 6226671) (.fork (leaf 51143107153) (leaf 6243057))) (.fork (leaf 51277341265) (.fork (leaf 6308601) (leaf 51814277715)))) (.fork (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373))) (.fork (leaf 6267475) (.fork (leaf 6390531) (leaf 6406917))))) (.fork (.fork (.fork (leaf 6423303) (.fork (leaf 53156618839) (leaf 6488847))) (.fork (leaf 53290852951) (.fork (leaf 6505233) (leaf 6431319)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6513241))) (.fork (.fork (leaf 6669093) (leaf 6595163)) (.fork (leaf 6677085) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164b05a98282410460ae90496853645c9121c98400829c42f1a098311c4853c413ea0af90ac6858342c861e5d1c248718c3c661773042285ed46c9217b30fd9821cc2cc609630eb187a4c1626164b05a98282410460ae9049687d645c931f4104e44d9261002178d0b8a82c542b8a1dc50aca87d3415021d29058c4e1263bc6151304a982ecc38960a09057485c5410461cc10a6c870c24713178d04c1878346512158d0f7a8590c17ba1723058c851546d130a390b3687ff275131e0d0e028cbc265131e0d044448a2628a6175313b84b226611217049a44c70a43ff216389c44c5834140a34709844c537427f20be89f84c76343c1a2b089b84c2fb46b6127098a6587aaa76130acb0a9d4ac26171a37a10ec648c26701209829e84c50042ce21da50b5a856c415421bf10a688582459e12e098a00859c4124a17d50ee0824c43ea21cd10a4486fc268131f8d04668c02270132df11b508bfc2601315830f2182d745ce12ff18bc68b7c45c22158d05798218c28e615f31f784b7c62f1a0b8b0bc58718c2cc61c7309f98fbc65ca214549778c24942c6215d49378c2f4c3a713af18e3182e2a55e33d410b9e4cbc651e208889178c7c1c3b6a0a469678c2d543ea134f18f1187b0a49e31eab0a65871aa51e308930e498718c12c61c530a6989dc63cd21e189db8c560c2e7a14dd0f618500c15452d7184738d5c63b6a1de692b8c25547e2232d094b8c7e343fca17e50f12886425ce31c3d0b9e4d9c62dea158c9338c5d4c77013a718b218ba443e99327184c18fec468e22ed10b214d1c617ba1723058c8515439fa0a2904d24fec61002178d0bc882a0429921f690574870642cba17a91ad8c27b43e9925b185388260c15f216f91cd0486c6130616431ee88797429920ae89d58c5df42c452ab18e02828147b4122b185388260c2fc614130f8985d4c28e61d8b1fe885bcc13e61c630eb18778c2a2609530a99884c4108a1c050502853c47b4224d10b21484c610020a7104c187c1415f216f90a788590c11120bdd0a2a8ee043a420ab09c18c2be4108928318e318254a606314cb0a3d8588a7fa317e30f8985d4c3b1627509de8c29c4130616790f3c821127ba309830f86858342c8616f90f2e8ba44104a17149f68c73243e992ed18f2e82ba45d2217150a648209265a309551168c7e343fca17e505128864249a30a090f2e82ba4730214c90e184fd4677021e6697a8c783429e137518bfa8588a4ea30a7104c1856343dea09f50b21853c4140a0bdd058c8222477020a2905584f94612aa3e109728c77743e9936518bc68260c2b1a1ef50b2182f74140a0b191dc085c8c14da1ffc9428c260c2b06080d0b068590c13861ec31dc8c700c15452b918a008238412c21c409ec8c24cc10892d9192e0850026b231fff04858262c283a170298c8c532c2fd521918ad2877327d230a2d0aae4ba4638ba087d041149a462c061fdd05514aa463df208229948c7ed43fca14010fda88c42692314f10f09858343ac6084b0b21482462c4a1c409f88c726c2d361f4b0565856ec2a7635109988c7f94462330a10492871025a230acb0b4d4d446397a21410a5e4e4462e0a084905488734242231fb51f08c70943fc92e1184c187a8c134616429d08c500415c20b610e204884617ce089d0a4b4b0461002178d0fa28701c178e152f0a578240416022ae10eb349f8628023d010f6d8572c11c2096104e5871026bc308c9056c497862e961f4b0e154a786171a1d8d10f0c29c413061e0d0b0689b8629e215f50b214ab862e0a34e111b08568c28f21eae9a70c948428261ee1043182f3c11660b649fb0c2474383a1dcc9bb0c50047a021ce114004ad8640021c4099b0c2c24116123618b828260c2e720bb90fdc851e413ee16d70f5787b84179e0b651d1087fb462421cb30559851f410c6166304b18762c3de6158b0b21876342a4614829bd0c58347b4127a18b1887102774316ab15d0c7d2c3b5533a18506870347b430a7104c1827d43dea39a18a788590c3c261d6304254fa863e221bf09750c5fc437e136a18f7a8590a4d4314b10e9c4ea86106209d89550c2554124a0be51a5082cd43ea934a18ac185c34638138a18ee18a2862a4616429850c7e342fca1fe505d288f026e431dc30efa49c86289217049d90c7d2c3c752b218a068f4847f021d8c9e90c503417292d218a788d486121a16429290c29c42b121d890a784c48611c608b318104f8862c1a16429710c73b4156936218b218988610c61d8a9d10c2ae43fda1d650e418f086156609630ac54d0863f1a1f6d0fd24e08614b217049410c598c3de5302185b2875943fda086097e0c7d2c2b7537c18e2089f06124a1fe49de0c5c14160a33c18a8687a2247831e250ee64f7062b06157d051185f524b831d610e7087102538317610e204c7062baa0bd50e1187fd25d8308451b60c701429e126c18df8871042f560acb0e6548b062ce2170505c487e2437e124c18e0187b0a71831dcd1460c280c15d930c185018773241831f230f614fd06171a2f4184fa853c26e83098304b98762c146a33418e068590a4683086305794f5063eba1dcc96a0c7d2c2d5535418a68873442b22161114204c5063f2214f090a0c7e342b06175d046e8b8024c8316710e9587cac29a21c890f284f1062caa1f949620c283429e134418e5e89106670214bc9c20c514437e128418e8a87e5440832f810ed94fe0615e62f818431851ca6f0315ab0f6587a6a77031ff90e1482c6267031f8d0ac1820f4287a1dcd05ae87b0a730308f9046482ba2630314011f8082b2c39960adb1240874ec2b9608ab1140c534439a21c511a40c2244388124818fc6872f4297a1f5d1040c20f43b993f018b3887cac2f5627018a688734414a233018e4886fc246031d9913004f4063f1a151d050e877324a031f8d0ac1872f4297a1f5d0a6e8b8063b9a1fdd0f61498063ff21c290f0c4a8062b961eda9900c53c414c63c018b318284a580317050ac18768c17461ec29400c710460031edb1000c572c1395) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec10a55874c26e2b1fbf0e5f876fc3d7d2b158fa58776a662b1d930f058dee4103a1c689a8ac59c42e0a15830a6d8736c15b616db0fa58532c15961ecb052d82d6c3cf617ab05dd8716c69421bf10f6187d542a0a3fe58a86850f4772137e58fa6820742be608630f054cf9638c615d291f2c23e411d13de584fa87bd429e2164304fc8a7962c0a084498f2cdd94104921e591028764a7dcb16c90e344bb963d121bf09b72c7bd4557214f09d72c5b2479ca0ba90bec8796279cb178d0b6482b643f9a1c689c72c5e3457f21c689872c25a411d120e5852d82cec11fa17d49bb2c54b4105a1c689db2c590c56cb1ef504114cd96280215830a508bd146b7135658a6d856ec67013965855c8779a52cb178d0a3482ea4285a15c89732c7e3413aa15d50a56878c411f932658ac18288c284609d49632c51f468cb1cf90411491962d921f4c9c32c7e342b06179d0437825545b222da50f9e49e96101a158c9dd2c50f4107a33a58f61877344b320bba96d2c78ec6b4b1f4b0ba5496962ac21c409cd2c50042ce215d10ee88589c3c8e1c2710528de047ca12aa58bd288912654b16710b18882942d621bf10f4886fd42a1128a58fa58536c7e2120a58b828251438e12f2584dc85c126e4b17050b86876943d6226d9041e82c342d6a09b90f01494963f1a158305ce85e7416de3e5104aa85a6c76121f3c9d12c769456c12a258492858c417ca1fe50e3889f1455420b3505ea857542fea08fc9fe2c9614115237c58ab4872624f8b16710fc6858c438e20b351a5082f542baa16ad048488b62538b17051f288726c3e9615450a6d895c24d8b1f670af38cb12558b1fb90b824cb1612aa3e511e62c726c3e9614db0add8b0047e2128c58b86876842d6a165105864bd161436161b0a6582b2c3b7617db162248d163b9a3d45841e85cf25a8b16430b11858346ce139458fdd8572c10d531458b388726c3d361f4b0f65876ac2b561bf10518871c2448b1f29041e8cfe2588b0aed0b0187b0a488b17051c22c7ee413ad28458fff8287c2fae089d0bd74be162e7a1f190af449e162e7a3b858a6e87b0a570b150d13484ce1617aa15d50e11823f25b0b17050fdc87d1a4b0b1f8d0ba58732c13961f4b05658572c3c760bbb0f6d8b00455e132858fff8519c2ece089d0f734d21613061f050e7c874e4610b16fd0b21482163e96174b0e204bc163e961c1a9b82c5c143ffe3b058fdc850da560b0983040285cc4108a08890e7c8d4824a0b098304fa853e42b1a2e911f104f8163ffe1e0b0b458c8124c0b080104a0879043db132058a0e87c0a440b08630a094f0161002178d04c187b2429821f4d04f6851a414da1f0304be8570c3dea171495fccdee46bf133f98ed087a6428560acb0b0d4d7e617da1f4c92fcc79742df21ce894fcc200414e21ed10ba38231c398e08c913bc4ebe6386e20f918bc4cbe617721704917cc504c2c26086304b18794c2ca627b8947cc78dc11921fb6907ccf2e43b6d3f7984fb823242e6d3779847c873624ef30801053885b4413a214c704638731c2d8e3489047c898e439b13179847b8ace43852098e973cc218c47b136798b388560c3d861e0305be8588c2fea1bf10b58871c429aa0ab4943cccee42b0530798a1e87b0a40f315690a4c4fee610c615f30fa64dee67772178c93dcc25a43ed13bb98e3487eb4175133b98f918528c11693db98bc58b8425b7308790b824d6e628021f210a5087a6253731f4b0a6d4c6e62f1a09290ed68bae63c721f030bac85ea275731e0d0ac64aae62c0a1642995cc7f5c1192080e9e5cc70dc11920a0e9a5cca0842f2524b98fc68560c3afa157d1700482e62ea608630f294bce615960bba9b9cc560c29461f230b5a4ace62f1a09830b5e87af42b7a08f704c78283c3b6e1ff90f9c823e43c720ad9131cc2f4c10c609d2951cc218c29f214130a784f0e614e2098305318598c1426178b0a788590c29f2140512ec4df662ce21583047a873d413a933d98e3185d8a47b30a710a0987c4c651214f092ecc7e8c14c608630b31858cc2f163f98976cc2ab4105136d99688854ea4db314010b4c85a84393132d985988ca2245b314210b6a8542259b31d9305c98218c38c61cd30ae9883663cb20ad89facc218c2c652f59843187e8a6eb30b3505f249d663daa09ac9dacc590c56b31cf904224cd662cc6179291acc588c3d853d598b798718c3895355984e98222c2cfa09d894acc988415e5315984ec8274c2ba608630e318762c3c663f98952cc70a43ff208f9046482ea468b31d930bc98218c2cc61d8b04998fe665c22084497ccc718c172537998fff8ce64286e171d04eb4ce663ffe1f1d0a4e851ba5b33147905dc8783a4b330acb056d4e6662e0a14790fdc858da433316e10bf34fa662dc216fa974cc58dc2dc21de6934cc200414e2178d04c187e8c3ec617e30a0987c4c132617530a39857cc38161c8b0ec58252c52d216f304f98718c3ac6151304a982ecc29161c4b0a998c3a44bd214f1057c8282477d216430b068281417ba172304228515416321c6d059082f643e9a0b2905408597455513be98bc68797415d217150411853642a5a1e7c92f4c20042f1a09830f0687014651224e90b2185be43cba0ae90b8a853042a5a0a810e9088c2249d3178d05ee8d5a42e4530e9853885e3413061ef504fa8aac443c216430a7882f742e4632891ab4c515416321c351b444a5a614e209831f84891a4281a158d0f7a827d4556216430a7882f742e4614351944491a610020a7104c18fca46ca21e0d0b068878429e2164312d88797455520a810514898a42f421ca51c2485c8438c61cb10f198daa611721ff904224eaa62cc61d129554c200429920ae90ea982d4c12c61d630589821cc141208c10b8a4fca614e2098310e4870143e0a1ff905028aac429e217fd0b21856343cba30290b8a82c542d2a15951914898a6709217b50e3185dca645308010bc6859942b8a1dc50fa682a043a521e6c9814c20042f1a17b30fd9821cc2cc609630eb187a4c1626) (ReplayFast.packedGroup 6 0x1d929961c5a2c7286098a9e61c27742e452cc38f7e850342d4a0a349c61c5034146928c38fc68560c173a179d0f9e4bd0e2e961ccb04e587d2c159615cb0f1d82eec3db625009aa1c7bd47c4125438a5282392728708630b3187bcc171a1d8d1721c27d43dea30429321c20042f1a0af30f798218c2cc61fa30e598ca0a488709830fff8248c2fb9304385388260c28261d8b16904de0e1046164293c1c7ee417cd3b8384c1857cc27e608630b3182bcc2f16218292c1c218c2cc61d8b0f798860e171a1d8d0f7a8cd026d070b8d19d0876327507210304c14aa0e10c6168a9941ca20c3e9a1eed1641c239429ca0aa50ee282a02510715c50ef685392410714010f30881f25e070a7104c1857cc27e608630b3182bcc1426178b1a81c2e343b1a09f50f7a8b48262070af31f844840e11661cb305598218c2cc609630ec587bcc2b160b8d0ec68520c3dea28a09c01c5d9c176a1de69801c50042ce217050fc68560c2e1a17a3183e85d2c11961ccb0b658272c3e9614cb056587b2c2b961c2b0a358296c16b61e3b055d82aac29d60a1b0aad8236c3cf617ab0af582eec38b61edb19c08b6e4297a2c5504a287114148a15b91fe2877843d8215c10b60875443d3216990e76853b42ad21e830a6e8edc43d862a550e78854243a1a0bb1046a82ad260fb37bd0bb3481f63ec21c409fdec7bd459292fbd8ea887a626f7b17050bc687e342b6a08e705bd8539c3f4e096704f382b9c3ece1d670b23879545bba1edd0a1e858f4587a15bb196a87d2c179a14ad0fae82aec38ce1e830b9c821e42f7215b90a7e8519c2cce1e6705cc8232411f2363d0fa6857cc27e608630b318794c14a630e49b1ec57b4294a37b904948764c3cda08630e054b0f62802158319c087b0c29b60a230a1187d2c14b633dd0e20852843e423dd499eec50043d8215c10bea4b776280217050fc68560c473a1c1b050d8786c3e9614cb0f658296c15761cdb0edd825ec2e721c45043c85ee42b7214670b338799c72ba1dcd050187a0c2846355d0e2082904713a2e5c9aaec5004394233649caec7e342b0614ad05ae8f97649821e82972ec50043f1a1583052087b042b823dc10f618788c38060aa30f41820343f7a14ad0ee6856b4509a17850b4289cb410c6206c91cec50042e0a173904a287114148a08790bdc856e46b7214670b338799c38820a410f60857042d82389d1bb68e5144a39389d840085e34170a25210a098284c10c616630ec98298c27e633d5054087d343c522bd4928ec29c42f1a376d0add876ec3e9614cb0a35878ec157614eb0a5e875443d3214290454856b414061e830fde893b43e9a15f309f98218c2cc60af30a258284c2f162e111f76856343c1a160d0a78853e445d93eed8538859c42dea09f50a84853c43a121bf09176c260c40da16430f868208a49db17ed0ae285b245e5a1d2d05c98718c1015376d8bc687e34130615831d16887342f0a168505cc8719c3eba14dd0ee687b0c2b5a0a030f118c6b43e96167b05518203440da08630af98762c4e5a1f4d053e8590a40db08010bc68260c3b260af30ac687bd42c86178b0b318298c27e60a810fa6878a45e5931ad8bc68260c3c760abb0a5e87a0c3aa21fbd0f4c850a44e5a08630ec98512c5e5a1f4d09f98598c2f163b649796c5fb42d9208689396c20042f1a09830fd1857cc3b160a810fa68590c394a17ed0ae287bd4104617650e258718c29653a2d8b3887e342b0614db0e6d87d2c2996146b052d878ec15760aab0a758556c7b8214bd0f618e2543aa21c030e78854243d321e8305d8823545c4208a890e6c7e342b0624cd0f6182d7428463dc10ee68596c140614cb0b5d87a0a499b178d0fc68260c3c461c03152687d2c15761e830fde852b43b9a15ad1dc68a1345c2216430f86873e41046144b0e258218c38c615f305c98d8d2549b1f8d047587bac2cf60aa304068a1342b5a25549426c260c771a2e110b2187bd42b1a234110ba4ee362f1a1d8b189a85e2a471b218d05dd82b2c3996298c92c6c500429c225a494c6c50042cc229c090c6c50042e0a178d0fc68260c2b062c010b3085b842ec21c410ba58232c399616cb04e587d2c29960acb0f658572c2e360a5b05ad878ec29d60a1b0f3d85eac2bd61c5b0f6d8ce047caa14bd0e2a875442e721c4504dc82ee428e216990f4c822a42ad214290ad68233429da0b690a6e85c943d861e23055182034476a32750b1b859bc3a3e14ef0f578755c388e15cf0acf8727c3c1e20e5152a85bd42fe22b750bc285a142b1a0af30b798218c38c615f30ec58712c792a1f4c95bac85d410c60ae30ec9876cc1752146905648599462eb0b110b8a485d62f1a15f30ec587d345c2233d51a5c8563264eb09830ad182ed438de1faf0a2782ebc3bee20e50b7a8563415e616f304318718c3b161c4b145a48ed6130615890ec487e14170a148d185a82ed438de1faf0a278241c284e0baf0efb8948428261e1304318758c2896084b145acb1942c8530b5853885e342c6e166f0e8f82e9c3d5e1d570e238573c2b3e1c9f0f07853c428260a13189ac218c2cc61d9309f98d8d667aa1f4c931ac5e343f1a09830ac187d7429ba1dcd0f61856b43c461f4d0b2185fb42b8a1ef50bb2824542d2a158c95eac57b428d133d58bf68fb9247ab35b90e204f7562e0a15830a1e8ce043d861cdb056d8537429960acb050d857ac2ad21c450a4c4cb563f1a15bb05dd87d2c15961e3b056d88204297930d58e65883565e722c009faac2d545722174b0e658272c3e960acb0ae5878ec17761edb1220495563b9a08a90fae8df1262ab08a90a8287a627cab14790b824b9564f2a1e3b0fa585d2c57212a558b3886fc469422b850faa4b156280217050ac1852843e4235b9054c87414770a15689bcacc7942f19279585aa8ae44399609cb05658572c17761edb160089102732b0af30ac64a65614e2098305798512c2b1a160d0f06853c43c261d6304258f2562c862c95853e8208a692b28c1158a82aea712b14010a6d8d4543e96))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c9b8b828251428f208790bdc8279c5c221d8b04318794c3c8e16670a3385dec5a36231b8f1d8d69442d52d1b8e5e851746c36174b17a187d2c38ce3e1b85958a06c7301361b98d587d2c29b615bb1a65894042d361c671a0dc2b2c73021f2b140dc584439a1301b8b828dfac2f4e2feb8a3c8791a6fd733eb0acf8efae2e0a2beb8a3c8279a67d72e110ec582e2c3f1608630e318258c3ca61f530b298ebac148e36eb8b82851e42ef53aeb8400829c454d61fe1040887fec290e1c47053a8ddac61d71e3b0fa585d2c5722216a9bb5c560c297a1cbd0f6e851743a32374b04fd87bec287a14dd0fae8cb543d85216b8f1d854ec3e960acb1335c536c2d3634ca9535c5c14128a346b1e35c2c7c58d714790e734d1ae2e0a272b0ee78755c3bce0bb904dc859d473321e0f0ec78a2ac5b2231ab0fa58536c69962eab0b4d8ec24397931ab8a0082cac39362aca9755cd32c3936169b0fa582b2c2b76153b0a5e89404670217b7152c873da515729b317a1851742f6e08c9152c8c3924e5717050fc68560c28f20a750ab38b0ac2e9608cb0e658272c53661f4b0a6582b2c2b961e3b055d858ec17761edb1ae5852f258571f8d0ac18872c572234cb0e4d85a6c3d361f4b056587b2c147615bb0a9d826ec297a1cbd1ae5c92e467021e830f9185db4387921cb8a6d87d2c5d970b2b0e4d8ae4428022acb8ff285f94124a1c410f5085342699733110a004932e159617ab17514a32e3c761f4b0ed58ba8a7e971c29048c4bd2e57421bf09ba5c200414e217e10408873a2669709830f1987a2c61e608449aa5c5e343b16178b04318598c3b2613f31c05851a438d209fb0b148fb426497208b17458f12e39921c689625cae447ca1344b8400829c42f1a09830bf08204413f6330b0a34871a42c521cc90fa6857cc10c61e530b458b82a4b17380b13058598c146609330bc58f5ca5d17178d04c18764c3f26086304b1857cc3b16158b0b218720c2906087d1845c7bf43e99208b84c18590c3b160863044585a2c5617097d0e414cc2e13061d9305c987e4c10c61c6304b18762c12a6158b0b218b82e39d215c30e414982e38d21cc9040085e3438d214690a64858a414523af29c05c298c2f2613f30e348732465e52ff38bc68260c14ba15c30fa6827f43e0523f38fc6852f4117a0b2d0b6e497ce3a2225f89cf9c20042f1a1c690a3485324399209290f148ebce61661f4c9579c50f4393132f38bc68a2cc3e993cf38b0685c8a59e71f4d0b2184fcc2cc6178a9479c75846ec130f38e918520a41e70a710579827cc10c61d630a09854cc66e738310a7848dce380a17289eb9c260c2c861e050b7c8211272e71d190b944a5ce2f1a1f4d0b64827e4108a0a050a0285ca274e709830b218781456b1227385648eccc3e992c738a9687b243eca3873859082a0250e71ca504724c1ce292214510e204fece50620b9297d9c76ac764217ab043582b2c2b960adb0fdd8e6ca5b671fbb1a884d6ce2996093b045e4e6ce7a02351094d9c5d2c13961f4b0ae5878ec3db63d010e5e4eace11961c409559c5e343b261f9304318258c2be6158b1e3187d3251672f3304004c2ce2fe60a810eb18558a5e671c690a34853247667152905404acce2f1a0b4f05678ef442c66093304318598c2be6179304c587d3428d2363385368520a4c670a710bc68260c3aea0b750bf78587c131a1f4d1c19ce70c15e528338bc687ffc6fc920339fa9853c27fa71c630fa94bf4e50c61f8c9be9c7e8c4682158c9de9c50042ce208d10a6882a4411422ee49ae9ce74c3c0608b49ce9c76c4296929d385388504c6d823ed384c18762c129617230b214eb4e2cc60a629569c718c2a2532d38fff8cc5245a714010ee082f042bb134d3856587faa49a70bc90e204e34e282a14949469c218c4de130d39c32859d44a493f539e0084fca5ea7170504a285514388a0a451ea98944c62a53d538b82873745ca535538b8282ed42ece295385dc877da62a73d130b828994c5ca713f705dc87d9a4ca73253134982b1c78a532538b828ea4c2c2d3c538a0089a4c2bee160f0ffb8503c2d221d550e5e8bd0c3c76093b0e9d87d2c299615cb0f758706c2fd608ab16d182fa411a21cd104e0875a4113223d49349c5c1475270bb90edc850042d221d550e5e824ec2a761d3b0a6582b2c2b9617eb0515822ac5b4608d10e68877243e421de09e89c5c143bf60bb90bbd4944e2ce215830ebc85de42c9e1cdd0b488755417d232630e5e4a84e14e209830478875c42f0632e29a09c59c42b0616910eaa872f43c76093b0fa58532c3b56179b1751823d415ea1c949ef1c7e8415012de384688d78e3a7615cb04554e78e2e320aec94f1c50042ce2158314c68ca8c2b820a950a4a823d4282932e39de8878cc2a661c630eb1853cc13e628e38efa82e3261c71d550b48872527ec7169105f44bd8e17d22c0117e082faa76c713f51d584ad8e161214f099b1c5c1452c61f4b05f5878ec2fd216450b9e4a58e2ce217050ed5856ec37e22c010efc85cf42fd2326398c8824ea44c7086318814f18e2f1a09830b5e87af4110538638ae28539250c71dcd1831c536c15b61f4b0565878ec17762c01045e4ae8e2f1a0abd044f87d327b4714fd0f364b68e2d221cdd0bf44968e2802174b0f758706c38821569136c4ba8e2ce217050bc48212437e12aa38eb482fa2654714010e20897843bc12ca3840087954590524a38ecc82e643c6d28a38a00870ac7a4637c29f91c7e34153a1dcd14dc87f6a764714cb0565827ac2c3620789e91c5b043bc12d2385cc823246f7125238a7c827d412220a089891c78341722158d050a85e526c4716710b828560c3e9208c90e3385fa4288a1df909fc86fc43d861c030a8682a8a7f870bb50bb34bf0e14a21e889be1c500438560beb0ef0827042fd123c38fa582caa7b8717eb16e1c532c2e5535c385798990c738708630af94a70e1592086898e1c796439b121c384008230428492ec38b2a8950a6d8708530eb185aca7587147d0b214ab0e10c6) (ReplayFast.packedGroup 6 0x1f4b0a65876ac3dd617eb0df8875a43bf20be8977bc73742d222de3045e4ebde2bf23b62957bc5e34701628f7127b87d3459ae15c8927bc200458e6178c947bc2004771a0ac91d994fdde28f2086697bbc260c46ee1df5179b82f0c12d22ca691bbc29c4130615f50a04895de2c861f690502825a262ef13f314bd8e02a7cef08f904224b9de3e9217e89b3bc21ec62ae147a9d3bcc15c78952a7785388260c3ffe08c9047c8a9645e6e1e711adb85fb452f615f30df98218c12c609d30a85892dc3da6095d0ae1883626b6f0a7104c18e02c4c1637d70b318764c17262cd90aa98218c38c615c305748734c2ba61ff118e1492de3b261e530b1982ea4594e141904224bcde14e2233714bd8e02c4c1616631feb48cde14e215f309f98218c2cc6163305098bb02626f166309f98a5ea7c6f16631c054b8de2fe214f09b1bc2f24284126378ffc870a4108a34590a34858cc7386297a9a1bc5d2c3b5626e69c1bc7a84406d28378fa58c0de16561cd0901bc524438813fd785098db0468b137d785388260c7016354b0b318590c1426093305028cdca4baf17051cebc51e42dcd29d78b828c75e28f215e690ebc7e342e9609cb0fa58572c3c761edb0ee6824742eba1cbc966bc20042f1a1f930559851a438d2166d0a6087d925eaf3f3b0ec94dd5e29e21df51eab87f0c108933578fe8853e413b13d57840288dca5aaf0a710404850241581395785f585fac62af1f4b0a6585d2c3b56172b13734995e130616430efa8501429f208449e2bc29c4130616430efa8748c38120844982bc29c413061d9305c985e4c3f2608630e318598c12c61d8b0a79824cc3de6158b0e418520c10fa16430a918748c131a08450e04877d2652f178d045982acc10c609630af98562c6c661f4c984bca5cc2c8520978bc68539411ca14250e9982ccc10c61c630af982e4c3e9a166d0a344945e2f1a3c170b3187bcc171a24170e418562c12c61f9305598cdea642f1d9304598fe9a782f178d0bc9872cc66f524178bc68260c3c5a1dc30a72877d429661c630a7949f9e15e616f30f798218c38c616630af982ccc3966297b13934a79e10c616630a098762c5dcf1ef317434db9e7caa1fa69373ca63460f53ae797b3820043fda1c83155985a2c2b16086304b187e8c1566312705404fd9e2db2296497b3c20043fda1c831559851a42b160b2104b182acc11c935678f5685c924acf08a51c614e59e38c6146294b3c57cc27e608630b3182bcc6ccf178b1333c2e343b1a0a7104c187034141a26e09633c7e8c2ac608630eb18764c116617f31fd3c5e3452f6277b0a3482394574f166d0fa64ce9e10020af30f798218c2cc61fa30af985e4c3966297b0a728c29c38d214c105404ea9e744e23fb1c0382bcc73863fc69653c232447c934a78e6e85a4468262de30e5e4c29e100217930e59851a4164208e49393c509429c93b2784008504c142608630b318764c11660a630a348a49e70e608e49893c200415721fed0a728530438d126278ffc8fd2a744f3cc714bd8ff1c684e1413141388d1a684f2ac71ae38762c504f1dc50431822cc29c93fc78bc682bcc3de608630b3187e8c396623c79651853942b8a1f4c9ae3c2004558e1d8b0bc58218c2cc61d930e99822cc14c624c705404ab1e14e2098317088d40a798f13f317818598c7b7124c7840085e3429ca08e5055282c8428d21fa90ec2854b43e9a2f030a1248d1e1002178d0a098284c10c616630ec9822cc14c613f305408a5ec29ca08e5055282c8463f5224784008dc1c700e2d8710238ba1c2826378705094811e10021d8b0bc58de1e10c6166304598298c27e60a8114bd8a1ca5b0f228717438762c2f1608630b31822cc27e636869743cb84453c1368794bd8aa1c750f0bc50a724aa1e2f1a297b1cbd48a1e2f1a141305098218c2cc608b309f98a5ec29ca2ec305e287d326e0f08010bc682bcc3de608630b3187e8c2be61cb314bd8539411ca2ec30e5287d34178a0a809b03c29c43f460a6304318598c15e60a131603c2e34680f1d8d1203c27d45ea1380785388260c3aea0b750f464ffee10020b410ba0871a46d8614e495fdc7d2c12d533fb8b6c8572247f70a7104c1875d416ea17ef0f468e0cc52f531fb8fa6854b43f513efb8baa828d25df715a31ebd821147eb215f2957dca294393532fb84e58a80457753cfb8ad1821142c66093304318598c2be6179304c58b5ec71c9377b8bee8f1024ef7178d0ec9822cc66f71c690a96853927af737090bc64b5ee2f1a2b3304968720a72f72ec30fa64a5ee7cf6178c98bdc24b438d1217b931d85e327cf717ed0af687d326cf72fb3133dcc1ec74f70b2b045587d2c2b9614db0add874ec6a21247b851482a0270f723c30a6d4a1ee7d421c40983dc50042ce22ea31c888734429a230730df84aeee2e961ccb0fa582b2c3c760bbb1a88496ee14aa140d0f464a6ee5722318098ddc50043f1a1e3b0a9d87d2c1596174b0a6d85a6c3fca17e50512858943b9a0ba50e204a2ee11ba20c0985dc791c572120bb8b5687f227e77086305e94bcee14821c409b9dc5e3411922a591969825a42f9a23e49e9dc5c143ffe2e3b189d8267a727717050fff8c4ee28f21ee6909dc5c1428f21d66971dc88ec547615ce931dc2eb43f5a1e38951dc5c1428f20966911dc5c146fb6243b0e4f4d0ee2e0a243b8a3c82b9a707708010a34871a43c520ac905404bf6e10c617529bedcc06c1742369b05238773c163e17a70acf8b8443b160b8b04318718c3ca61f53136d859d43bcd26db8b8288c6c297a1cbd0f6e85174128a395b0b1b8779c17721e0f1ead8c6ac3e9614db0add8d32c4a02169b1a0d85eda7ab7174b17a187d2c7c3617b69cadc916c2e961ccb04e58bd0c3e960acb0ae585edc16561ceb05dd87b6c6b3633810e7b4916e50b61f4b18d54a16e29b615bb1a65894046702169b04cd85edc39ee0acb0ae587cac2dd6359b8e68853442c221591057482c643e9214290b344da6e14ea2a9b163585c12553717051e4d851e42acd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x524105d4871a46f720bed0e819650413ea1ef528a0853c42c861d091eab8788c108a17230f61823e43dba08b70a6e85cf43c76153b0fa582b2c2e961dab04d58710437e21eb105188a6344149594185388260c3f8a2d571bab5450614e2098304fa87bd429e214310b2185814108a172304fc8544415821e150a748286412d1524185388260c159214c9045b8f7945ea54c41840085c142f1a3d7b1c72851a4db020a810fd18518c14c608630e318598c106616330ac985e2cb7021f4d04949ee061372170eadc0c5e341306084d0e6485b24116e2f5304fa87bd4612d6d8185648d54a9b0308010a098704c142608630e318598c3b66088b0b45871cc3e160a6309f9897bc7af638e5045b851a495020a8105a082b24780a2f52a540c20042f1a15210590828a42a521f4d049687c0c48861454aa40c5c14c102141305098218c2cc61d930b4584fccfa016081ad808218c3b260af30b458f9542cde2e870bc58598c27e65d00ad80c5c142be61d8b17738598c2f26098b3e80dc404ba03178d1ebd8e3946b3e14830a34824b4551d79018e8882be41411690197a9822da92033e550b375c40628f2166ea880c5e3438d214691c1d85b24c8016e018491874e29c0314dd12ef5d80614aa15aeab00c7d2c29b62f6ea300c5004138216c10bf45a8063ff226370e148d1645c221469189b85e2ab8033f610fc65b0062f1a383b0a348cf54c803156304948758c2fe61f4cb400c20044bb234590e34851a41592247a9fffcabcc3d852fff847c8d16473e527ff8af68ee3277ff14dd1a048b22447ff15e9044887f225bff1bf11ff287b0a4bff0bcd0fa64e7fe29723a5e94ffc7e8c2ac608630eb18764c2fe6297b0a344ebfe179a14a50fa64cbfe3aaa2f2f16774f3fe281a08a50ec68fe042f2938ff8ec585e2c10c6166309f98c85a5eff353f169f4ddfe280209830ac18b8447b7e1edd049e828f448fe0b8d0ec685bd4101a160d0e4a822542c861d2504e1871043d861ca317518ef4c12a2307a923fc5e3415e61ef313f38218c2cc6084d04c985d4c2f261cb31e0b8acfc29c93dbf90df85bcc4fce1c6304a98bcfc3aaa306290dfc5c141306158305c687634281a160d0b838590c50a209c30fe187b0c3a0a090504fd84fec11722636979fc517439ba1efb0e64853a2567f152d0442822e472e61fa8969fcb84447bd353f857987bcc10c616630af9872cc52f6386315434d8fe607e2e1111ef82bcc2de61ef304318718c2cc615f305d9872cc57bd303f8ec585e2c10c616630459876cc27e62bdf8e8a85714550d23df84c182e346a861d8c9aefcf9542acd25df8b828d37c130529df8f7a8797471bd21df85388260c138616430b06856342dea09f50b11853c43ef229e49a6fc270c27f22d449c6fc29c42e2a158d0e888bd427ebf3af10be94bd7e3b4a1c409bafc7e34295a1cad1bec4ad7e2da61dd3106c48d7e28020a710b088744411a214f10f90874243ca1215f8e31877ca7cbf17050a248a6344cbf22810a004e97e1002178d14bd8cf5438d222730a344d17e3a222f36922fc734429a216110ac88e6043ca608630ec58b8444d313b9f8a00859c438220a110fa84f67e38aa2e8696cfc29547d3d359f89f98262c6d3d399f8b82851242cea219f970f873427d3f32c317818da7e7af61c82934fc7ed4413e1671170f8c6ac39a214d10fa58724428a2314e944fc732c41aa2f42904fc25142e093f1f8a0085f9452e21ea114004ec7e28021675170f85344523e1ea1055085144628a17e4948fc50042e0a1c410aa28bd0a5c3f0b2b0f9587d2c1596174b13354c87e280226c10b384f07e3caa3aa6960fc5be43cba0822920fc5e847bc5381f84c1821f43bea16430a9185a325fdf1cdd1ef74dfbe5d461cd093f7c5e34130615f30ec5889ba47df1c3105044f7be2d221de91ee1873424bdf13f31ebd8e02a53df0bed1d3b4c7be1462150890f7c73445b86179a9777c2cac11561f4b0ae58536c2b761d3b1b578d44259df2bbb10418bdbc3e960b2b0f1d8c1ec728a351097b7c76ac2b76307b1af18d44256df178d04c18504c14261e1304318598c3ac6168b09f98212c29061c831b37c51f464dd266f89f987d3274df1705046e8ebda64df1c7d1137c590c39fa1f4c9637c5e343bda1eed0fa64e1be131633af0b31876247b213faf8ffc8853c789e098b12908598c7b2133af853885a2c131608630b318504c1266252117604c6be5506214e90d7c50042d421f210b344dabe3f1a161d1f974eabe58023bcf0bdd875a43d961dea9657c536c2b762c011c57c7e34117a1cbd04b68fcbe3a3a1dcc9797c536c15b61edb0fa582b2c2b960b2b0bd58272c4106307a9297cafdc28a225ce9497c7e342b0608990e288973c779e1cbd1e17877a4591208ad19d24f0be17d617eb0a0d87d2c299615cb0ba5876ac2b36172b0fcd8a78c60f53bcf8b82859145ec533cf8b828933c38a225cf1ae7c5514117925cf8a00878ec12761d3b0fa58532c2b96174b0ed58566c2f3608ab0e208c1ec282a15c10a4a4933e619e08bd14658bbda619f15450b824833e5e5a1f4c9fa7c260c3b261f9304318258c3b16158b0e418520c2dfa09fd0b21821f45565294f85b687a62629f1dab0df84853e2f1a09830e418520c38fa147d0b7e827f459e5224f8b3184fca789f178d0a098284c10c616630b4584fcc4b1d204f840085e34389208fb0aa382c5c112e1d97042b8255c651d2d8f85c7828bc4a41258f8e418520c38fa318f84fe87d32431f178d04c187a743b3a2ff70f5b4ea3e2c521f4c9547c29b43e99328f92908504c1426161304318598c12c61d9304598298c27e6297b0e34851a449ee1f4d166b8ecca461f176b18ab87daa5a1f25d7054f4d43e3c4616429287c560c1756086b0a658572c3cf61fbb055187b0a4c1f1f4d0aee82462541f145d05744c83e581e0a709107c2b0467b20b929607c504c3e2608890a784e03e10021fa30ba982a041452151897fbc203c65722ca71fd9871a257ef16710b82878ec1276) (ReplayFast.packedGroup 6 0x1f532d5882e84572225ef144f8719ac7e376710e339c9c41742231b170f872f4297a145d0a0087e342e1a5cf10f1282494a5e21c9b0fa585d2c3b56095b0fad8536c38822ea30ee6853443fba176d0a2882c347a1152f194b88fc7c15b624cb0a68573c62e0a09830ff28726c15361e9b0fa58532c3d961dab048d8d5943c56151b0b2d870ec16362ea305338534439a20a450ac88584492e21c790b338776411f208c91cc08794c2aa608630b3185d4c2e6614730ec58252c56be38891d61525c62ce2170539a885ae412b222d304c8854c4121217d4bb38c5004513e30bb170f9e9c64d3e209f0e208224439a1727184c18719c4bde166305098554c11a617b30f7985e2c14961d4b2d588ae442e9608cb0e658a6cc3e9614cb0565851745caa0b2b0e4d878ec2a56163b0bd58299c297a2ea30f6e88d7c7302166730d8827942b4a1c3d0f118590c3dea16f90ac68b07c43620b0305998be644c1561b18b828260c138a29df1c6f8590c3e1a2ab10b9185bf42d721e66ad58c500446362e1f0e5e852f43dba54b10ff28a5c42fca09251d1287b6aa96317050e4d87d2c3b56356517518299c5a3614d10b33856442d723f50af98ce0842ace1ce7157d8cbec589567318fd18798c4bb2086304b18764c13a632d30f698eb9286631705052c8cbec57216d318a0085f943fca1da51048594c6153614cb0bcd8596c2e764931973282252e26316751f28544c6386e159f055c8f18afc633f4f2880578c67af62b6eb718c574c9c631c630f455d8c61002178d054087d3458de3a86ad18c4ff43a716a318eaa8c1ea946308633918c504c3b162e86b118c284c3de63666be18c20042f1a2ec30e528ebcae86330cf197f550c638c616630a7987bcc51c558318f5c8243ad0630a710bd987bcc680e0914b018c7d34179a1dccbfe8c5ae42e095fd18eaa93f42dfa30b990ff353f465e5e36aebbe8c5fc45e9557d18476852a2cfa30a510df851f46448e16fabde8c560c12b615bb143c87b0ae7a30b2b046854f46397a34a71297871444b9d5dd18a098598c3de62c06bae8c2294564155d18bd687d32cba308f9046487da43ca6095304318718c2be60b9314bd871a2fda30b9905d457b463b26179304318598c28261d8b0f798ab1af5a309830b21858347da54ad1965187d32e5a3178d0436852943aca0a150fca5734644c61d8ab668c71f428fa27eeba68c218c2cc61d8b0f7988f7af1a31ef52468563462c8609dd1e79523463cba147d0411543463cba16f90474503463f460a6304318598c15e60a130bc58ab1acea30a2f31a851d462e0a15050b2885262d6a317050dfc8dd42e6a31f7d0bbe85b72c6a3152704cb85fbc2c3e1d1f1c0382ebc6b86096eb2a8cee142bd1455184318598c3b161ef3169f525461002178d0462828bc582141518fd18298cbca308630b3182bcc1426178b17435994614c21c010e305e9462c865a518b0685632d4a3176729288568c92015251aa40826d47caa166f0eda876bcf9c21d9305c985e4c3f2608630e318598c12c61fa30fb18504c39a617330a39857cc3b161de30a8985a4c2ba614330a798202c3a16148b0e25824cc3de6158b1ebd91444cd22355338c8851f439f21f03056c8b3643fb23458b8c8c29c4130616430b06856344cae1df50f2c853e410121cd8b348cd54c14e2178d04c1992442b1a1e0d0a788583429f216431748851f43e9a1f0304fe8b362c9230801053885e3413061f0d04fa87bd429e216430b0294c44380275110bc68260c109a1c7d0be2826943e061d2d0491858541729531184189344438fa1f030f6c85bf43cb14d118bc69d4463e9a27ef04ee8fb4a8a230a710bc68260c8fc242110b6487d348c2209f50f7a853c42c8627ef0b0287c0c11b20844a308c5c141306158d0b068590c28fa1f0304fe9ee0284230a7104c19c0442b1a1e0d0a78858342c861ef917489aa84386279010ae45c04614e2098304fa87bd429e216430b028211413f21cc913f79fb828fc30801053885e34130615af23709490415021c2122e097b84d2021cc90fa6907842bea1fc30ee1853c468b21f030b8487c2438da1720a0f0cf15cfdc3097d0f8157b86119208b70e6e875542d2225cf0e5e51b8614e209830ac68783429e2160d0b218d54c15927160be70c200414e209832190959847af638e50a349b6048b820a810fd18518c14c608630e318598c2bc609130549858cc3a661db305798542c28961c33050985e2c6f2a158d0f06853c42c1a16430f7c98584e2c279610e649a402f2c3178d0fa6857241252258ab8b0c5b2428fa6720b0b0c5e3453be2e910fa685724125216291d395598610021401053885c14130615830af9877cc27e617f304318718c2cc61d630af18244c15261e530b19874cc3b660af30a858512c3ea61c3305098294c2f1615630ac68783429e2160d0b218270c3df21ec3042294a84d542379505408a77c384208b70f349ea84175229650fa48b19428ba76a10b9e878ec12761f4b0a65829142e9617eb2750cd2042fd176a18f6e850f43cee17910a8c5ea863c520a290f025aa8612220a090fe88d54aa54308010fff9228417521c6922e082fb416060a810411875743c221f690a0c825a29143080130509b604150160a18400870048b820a710a3482fb416062f513390c260c3ffe160d0b2187be410461d5d0bb48232447dd43218400829c413061fff0f8693604b3821c0122e0851a47af609ed05f682c0c2be61df309f986fcc10c61c630b318258c15261e5304e9858cc11e6150b0449871cc3e160a5304d985e2c3da673c1040a97f0410121c090a04857d4108a164304ae82814280a09690f2c873a47ecd5fc185388260c3ffe14f10efa8760c3f860845119b87c242fba0854b9e0c29c42e0a098304fa87bd429e216430b0282e44111217313dc0517063c522f250b8756706100214010538859c4130615832620857cc3be613f30bf98218c38c616630eb182d8c2bc61e530419858cc3a6608f30ac98552c14a6178b0ab182a041482)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff4b3ecc73442c2253d905db823e411922a5913dc54f6616d23f012fa4853dafbb32d910b7285d2c3e960a5b0a3882f52cbb314010b388560c8db215d10ee882f44394e1e471e808536c3e9616ab052d82cec414a16e519c251b663f1a158322ac82e742f3a1f9d0a4f82a7c2dce64d905aa87b842e0a50d937ac85d2ac9b3170504c1821642f3209b70bbb8d52cf0b150d98b8282d5414b277590ed59bd663e961e3b1ae75dd6628022f250b4795564fc620b6f0eda8c1ec84521c250f7785cac3b4a14cb0e2085e6c29221494aaacc5a3ccab30a55208c515662f1a09831e808536c15b61edb0fa582b2c2b960b2b0b55851ac393617ab04e59d1642d7a1ebd04f38567c3e062f250b458562c131e086304b187e8c3f26383aba2cdb6643bce5f990e2a90162f0b308f904648a9644c16680105028eb0c59b14059a1cc829543ecd5f998b828260cc7321f67185d82d5414b22ea33fb48734438ce1611208c9d462c733095521ccc5c1461760a59183d5b6662e0a22c116c887914148a09b9300c9bc64cd325199351890062a3330b55208c8223cfed21db50a9b97b445e0608c91c7259a6614e209830ec782d5460f67f690e689440429de17b70b088764c172608f904648bffc54b208630e3185014100a22f90a298762c12a616430a78825a44be56f198fea98ba4e6321d8f0a77944043f265ed104b187dcc2f69731984c19406416aa41193fb4873442a6e16113a8cc23e41192380b0e348b3642cc634590a3e8294c2aa6178b12bb50466a2027e310ec982e4c2f261f9304318718c2cc609630af98762c12961c4b0f798562c8433178d04c19e0643e9a1c7d395487c0c2b1a16fd1b505e066130656a904fe8583475861f02a80cc2d548fd160198e2a9bfa280331f0f0f37876d4fc616fe9983d928a414aa47e8abf4c294438a2287aa3f4c260c3e1e7f690e6894404296e16110ec982e4c3f262fff04318718c12c614050af98762c12a6158b0b218bfcc730171e98538859c416aa14d13fb4873442e6e3f790b08823e454b21c69117c829dc68b20a51040294ba65c6e1bf0b174c255485d314010e128ca945ebe15e4a674c7b8416aa4e8918758b87c397a14bd0fe7923a628ba1edd1aa0543a63b9a0a0339d4503a63c8a1704bfb4c5c143f322b9120b453da65722307abbb4c72f45d462b9135188534439a26e690b6e52da629b61edb0fa58572c13962ecabeb4c56ec17761f4b05658726c39960adb3ad4515a64fc2307abcb4c2bcc2f1625deb4b4c560c383615bb1fff545a638521f911d44505a65d467e698e6885344dcd314010b3882244392238410e20519a62b76167b32d4569a628021f8d056285b143d8a17cf05aa827943936169b0fa582b2cf7a2153b0a5e511a616aa30eb0a5e95ea4df5215bb05dd87d2c15961c9b0e659d6a2df5315830f618700ce75157a98a6d87b6c3e9615cb05958726c13965708b9d4c92e43d060abb04dd87d2c3d96174b0f4d9d6a616aa2b9114b8596a62e0a158304e187bd43d86158d0e01850f43a0a080d05515faa62ce215830ed5856ec2cf62dfeab54c260c2b1a1ef50b21827743bfa14050b915caa613061f0d0b068590c39f20a7d3654c717410454ca98ac18706c2b7630790f4c512a638fa0ad8bc54c27f442f61482b454c27d4588148a98bc687ffc162a3e910a8a502a62f2a08552394851b412461f4d2b94c220c3f9a1482a394c260c2c862d3f0f7a85bcc38c60b3305d982c542a2a1c5d04125b4a614e209830f068d242aa532cc30fa6594a6382617230e318552ab253178d0af99574414e617551ba0584a62f1a0983057e87bf4dc531643043e87d32ec531ec30ee682df44bbd46298bc68d9bc13055a299ab89ca245ae14a29852a853bae4531f8d0f0e82c743b9942298e12857943936169b0fa582b2c3b561f2b183d510a613060b8d1c5087632d053151d059e878f42a7a0a1d17e9500a63ffe1ee6bfe4c724439a15fc984c187f0c2f860914bbe4ccd642f5157c98fc687ffc3a6a0b35134882a8c28de096d05f254f2628021f6b0bf582fa42bd20bc10fe4537263b5617ab043587d2c159615cb0f1d82b6c5b6549c9840085e34150a098517088d1644bb21d8b0bc587e2c10c6166304b182a4c116613f318bb8e97c52f61c690a348abdc391a6cc9b264853043d922ba70bb2593261002178d0540857241642152d0bb25c3262e0a17b90a3c8599a8193304313f78a74abe9351010ec985e4c10c616630a098514c2ea60bd30ec5824cc3cd25349853887fe446021c290422853e456c63484baa4c29c42e0a098305dc826e43bee170f047c8232454b22fff1cf9825a4100a140505c988f943ed214f10b218718c2b861ff10ae982762e49308ad1f91549262f1a1c690a3485b24751d5c498e6e85a44a7a14c49934887b0ae893169119e78eabac8930a5117505112639ba30e2bc24c7ee43dad584984008500414e216710ba5876ac38821bf10e1087424150225230a7855e2612aa1d550ad751e265d8608e50e529d8c2d71315f32f2884fcae713178d1e63903447f8e0b8d0ec68b90c10c608b311e35562638fa1f4cb2c4c21d43b5d45899ccf859d4463616110e5e851743a2951898459872cc831308630b3187bccdd131655391853a262e0a0a590b82855148d1332fb21988d9eab5130bab0df85aa2629960bdaa544c7d24135972898b82826d43f4e14e70eb382dec3c8e1ce70ab39a22413321d450e2c9482428cd6889a0448719c513e2b913044cb87c9811408985b485c14ce12146705cc85514a411570995c89b022ce1309e1118d8b87cd8121c9b0fa5856ec595e2c010a5e850042e0a1f8d36048726c1536099b0fa58532c2b96174b0ed5823ac6aca1f6b0b758ba8c3d721db90e6885344b412168105e095f442cd15a098a0087e3438822ed910d754826395239652f9887d9ca8121de6b604c9f04a5e14c098a008a27cf4e154098b828568c2c8e156705738279c39ce0967052c82954c7e225210a098704c142608630e318598c3ca6) (ReplayFast.packedGroup 6 0x57e584c18560c290a16850ecc82e642b521ea905338719c63021d550fb39b394f5ca51e50f4182aec2d761f4b0a65856ec8cd2147b3072547962f1a1f8d0fde875f413b21dcd0418856b413ea1f4d395485632f5cb178d0fc6853f414061d390ee6852c4179a1e0d2e72d5aa43e996ce584c18560c29b61cdb056d87d2c29960acb043d879ec177665a93072c590c3c461ec32fb2c55f49c016f6584c18560c123a5c010b418536c39b60adb0f6d87d2c29960acb0ae582cac2ed60beb043d879ec2f5615eb05dd8272cd4621f673b328766417320a670e338fc04cb521d3d0b218977c69e17665be328719cf4ca1d3d3f345e9961306158310ef951943d861d690f11996a42c857c6584c19ab1453be14050b215d1963d621c40aa32c8ffc17d164658a5c9eae288cb53a534a25e1962f166cc4ac32c29c42f1a1ea317088762c171608630e3182bcc38e615730545896ec4ace16351ed087cc416121bfd05d69cb42a74b1ca91a1d8a8ec934a15750a438749c2b2e162f048f85ebcf34b64852cd2d9d142caa4150a4d2cdb9ce34b66c5335287fec138e1f8f0ea787b3c389e648520a899d12cd4b57452d529ea967caa1766ad52ce084d78a58a5109d8efacd38a774533a287e8c14c608630b3182bcc1426178b1c038ba1ab14b69c5305282f842c0e08473242582962e0a29d715f59bc92be4b1c911f765bc9610020a710b8291f143e0217e10ff08204428221f710500854042e7209450bdc857ecbc4a363f1a9f8bdfc3b16178b1c7f8218c2cc61785045984fcc171a297b0f0a85392bc4b1d072e1282e643b321efb04fd91896b89216910e6e87074b80230630a6d850f43e96292f39e85709671fe54252e24997443df554258b7687074b80221d70a6d8736c15b61f4b0a6582b2c16560b9b0ab5879ec2f561d9b05dd850546efd47c5909d99212f78b0b9928a256f16938a6484b5e2d9714d38a170515f590f12c78b1d09198050f167caa0b7b0eb399212db8b3c1f1e6385e1452f67388b2e2c84ec77d669c53ba292712d38b3e550b2352716ce8a1fa305318218c2cc60af3050985e2c700e3d9ebb62c5954384d56c58b2a8541acd8b17050b2a851e42ecd5ac58bc292722d58b14b91f3b52b1616561750b962ccc042ea152c59dcf8bbbc160d42c58e7487da42c5a095cb662cb844c4614cc5840085e343e8a08c505b25131614420a80bc62c260c3ffe1e5304e98542c47ca0ad90ae182572fe8b0a732f28879cade8b1d552e2453d16ce8a2246bba2cf95416f557459f2a8791ace8b241f040051d163ffe37990b1b82274133d4b458b8287ffc14b214590a1b50d163e9a16430efe9eb42da8b1c9b0b4d87d2c1596174b0ed587cac9ed1594584ba906e2d28b17050a3c821e428cd5145b5428559cbc8a1de6bf22c2d547a755e458b8285ce42b721ce723229ee142ecd464585388260c9392317738648799c2cc608f904648a96414260a530aa9824cc2f165df904b4821143ed2140504028590c29e215c30ff88276413a615d304318718c3f4615f305c98e97af70b1fff0a3287b9c10ce1e470bbd82d9c2bce16e738648799c2e3a5184bac2c7e3416aa4b691875911a4fad21cbd0a5e82d74a1d15185847c82324ce626685253c82d549d0b4e890fb35da169d120a5509fb59a1611926cf8a342cd43c3d857a858a64854443ed16a85a38295c12950b14010b3885c1438220a1128428512411a16c859b8a87cfa990b170505a28becc458164858b2a8891a890b15b50b2a8999ab10b165517435a2162e0a1fff052c87c7aa10b17050fff82964170d7f058b8287ffc14b21e9ea782c2ee42c2d770584c887342ae0b2d990b8259c1612aa32faa382c5c143ffe15590a5c823e411924ff90b768e02c38d216630ec982e4c10a6345905298554c39e61ef30bc58218c38c61d630542857cc2ba60b330a4585acccc0a56058a3c8267acc0b68052efc859542f1a098332028bddc2b1a0b230b218570c14ba09d90fa68870c294a1764b202d5be43cba165d0b3e8b362d00b500505ab85c74392d5005a48085c74135e0b1f05238773cd5714ff98b8299fe428f20b1eb3fcdefe47caa1dcebdfcc7ffc97f23e5504cf52fe6a37243f932fc8f95416ad43f98b82851e4135d5df996538e60412d21fe91a2f8a9dacbf317052d7c8f954f5f249c918bb8598c14a61553049985e2c3aaa08450a779a9e4adf30983152c8501488f17af985aa859bab5f34af91f2a8767a95f352f91f2a85e9aa5f342f91f2a8291a85f377790a32979e4d9f30a8517088d1643b16178b0fc58b48c38d208630b318258c50661e5304e985b4c2ca63ce51b9d87962eef317051c109c4042e0a098324e48c5dc2cc60a530aa9824cc2f16084518678f95413721d8f152c8501412d2164316539434428ba14ef0e5e8cbec3c76298d2b00579e6c77208f9046499cc42e0a3e552744853bc94f26a7984dc8763a94f30983152c961e43b260b931a2c8218c38c614050a298762c12a6447984b4943442c855879840085e34a2020ba91691878a450660a810be68544415d21e5304a98554c10c61c630b318734c3c661dd31d7282112c77317051c108f9542f6e1ee10a249d6e6b572399eaadcc29c43b2634590431853e42826314111445c6e629f214f0a8dcc5c1428f20a9ea0dcc29d43bcd7eb98ac185d2c39961f4b0565878ec17762784a35cc7f444a457ab9847c8d782b57308911d8f5aae62dda151d0b8e99ce4136a1ee5365c859d413cd6cb98b3a8791c2bce16e71e8087ed429b60adb0f6d8239c3e960acb0ae582cac2f5609cb202c9fda4c4623e370e3359ce62e0a1f8d0ac199764157a1dbd0bde8769c12861d9f0af39f76416aa0a590a0085c1494721449231c877bc1372158f32ac823bc384a42290ed2871042c62149105ea873445b86165aa31cc5c143b6a7e31351cc26e42b1d4a398b3885c142e1a174b0e6587d2c15960b2b052d82d6c2f5622c104dc8563ca2021d9305c98218c38c6145304a999f6415ca095504ea82f543c12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdd0a2a511b63f1a09830ac187fa4eaaa1f672f9a9593428ba14dd0fae91554bf1a474d2e5682bcc2de61ef304318718c2cc61fa30a09857cc3b16080b0e2585e4c3966297b1cff85a14cd5a1dcd0a6d82b6c3e960acb0595851ac15760bbb359687a0c3d861fbd0f118de0acd5b178d0ad687d342b8a4e4d179685d943f7a14290f928d2543d055cad8fc68260c8d9a6ce52aaa877343e9615ad0595851ac15761e830fde9f8b452f615f309f98218c2cc6144b05099acb42b1a160d1a328590ad65b14010538859c4130615830f7a827d42c8614f10f11874243d867eb90fdd8572c10d61bf10e4885d447dda612d8e28824c438817e2d8400829c4cb9a15f30ef984fcc2fe608630e318598c3ac609130ec98274c11661db30a258224c38e60a130ab19b004290a168533e682b248d721dc5043482b6413b214f10bb2820e43a821e0d0444826543a2967cd8400829c4150222ed0e52858342eca158d18918bd02879b08010a00850a43c521e990540871445e7565cd8bc687d342b8a24ed2726850a41016140b0e318598c296617b30bb2898d43e4a1dbb35448a3028d9b178d0fc68762c1716178b04258218c38c616630eb18764c11661ff30e398298c27e61e1314bd92d343e9a2f2d0ae293934285217650fde87c943d060abb0fa58536c3bb638c0a3a6c7e342b060a030e018ce92969b08010538859c43f1a15830ad6824a4294a1dcd043485d9439b60adb0a608532c15960a810f3d85eac177631230f61853c47fca2ea0a726c5b242b8a1d2cab26c5004e4ea480d35c6875f49f1a084b0eb18784cbf1a173d0f1d824ec3e9614cb0ed5919a4fd521c6b0fb585fac2fe21c91369485fa42b1a1fc90fe08fbb2bf1b1f8d1dd28560a9f1b1f8d3672955543b9a1f4b041e878ec2e796b8d8bc687e342b06740d0b9e87b74287a083d0f61856ec3b760bbb0fdd87d2c29960acb0ae58296c16b609db055d855ac39960adb043587a0c3b9a14fd05e694834e51a08630af98702cece9728d84008500414e216710b868244c3b2608b33b06877cc27e617f30e318598c3ac617d30aa58284c2ac65d0d0a02820147b4214f10ac685fc48d72080d0ffa86fc415020a510f44870842e6a1c41059282752ba1b08010538859c413063cf30b2187bd42b1a080d0f06853c42fe246b90df882a0414a21e890f1482cc43a71760d8bc68a5ec3e9a09290a52821a42eca1f4904e2826b2a41b178d05c585e2c38c61663050584fccece9740d8ac1878ec2a761f4b0565856ec3d763e5ca406c50042ce209c30abe9e9d410c609130ec9822ccd6ea0b8b0bc58718c2cc60a0b053184fcc52f646f50b9e878ec1276153b0fa58532c15961dab04b5823ac3836147b0f5d8588cd6a21e830b7a86fc41406158d0528820343d321e8904d0822a28deb178d0fc687b74107a50f50fa6824a4294a6675043485d9429fa1f4904e287a0c157616bb0fa58532c29b615db04d687732a1eb08010fc682f345e5a1dcd0f148536c15021f4b235c821ecda525b759b388588ad6eb178d0fc68260cd9ca25df0b21851ec280a160d0a65824ec2d76173d0f4187b74107a14fd0ee685c8c179a154b0ea58718c2cc61df30b059d9d652f61f4d333ac24a4294a1e6cbd3ac57cc3b16094b367291052e4eb178d0fc68260c15e616f30f798218c38c616630fd1857cc38161d8b0e2585e4c52f639ff0a4285a14f56a1f4b0a6d856ec2cf679b504e1855f42c866db50f5d82b2c2a76173d0f6e820f4f5a27db58ee6877f44bfd6db58bc687e34a16a1e8304ee8280cc06179b58bc68260c2b061ec33f548788c287a3fe50e488590c66c61f490434824a43e9a1c5d1fde5ead62f1a1f8d0ac1878ec1576173d0f6e850f4107a50b50f6182eec15960adb0ee682f343afa1f4d0f41824a4294a3da2a85ac270c2afa7ad10a7e87a0abe6b16ed0e0e82474b8020a830b418536c39b60adb0f6d87d2c29960acb0ae582cac2ed60beb052d821ec2ad614eb050d8556c11b61e7b0bd582eec139608010b388560c9baa265f049e874f4d06a1ec30b119ad442dea1bf1052887a64285208a90e10856c43d12080d0ac682bcc3de608630b3187e8c2f2629c305405a0d6100214010b388ff9415461bf10406872442fd236230fe4829043f8208210bea85bd42b1a0af30f798218c2cc61fa30bc982a043c520868a6eac200428020a710b388560c89aa14dd051e87b0c6b723fe505518710411521bf104068290467ba1e990bf885bd42b22158d057987bcc10c616630fd18504c3e26179305408e0ec29e217310a428222289ab08010a00829c42b06170d145187084114235b90e50850f42d6a1ec3040682c342c461d090b7a8563415e616f304318718c3f4614130a8997556150246b90a7853556f78a1c66baaac75548c49555584c1999542b0545558a2e8c00af2ab1671043d829ec3e9615cb0ed5879acbe4a1bf0bf2ac584414115e558bb3856d411cd4e5585d08559ca8aa1766b32ac56ec8cd24684bd2ac29c46d52516938dc52956130608f93562823246d5209d90a02825a42c8615c31653551563ffe09650ab2829943cca0b7b0eb38539c15ce1fa734a29c32439ce1e670fd085e84ce8a1fa30a318298c2ac608630e318598c3ac615e30ec98274c2c661db3057987fcc289609e30ff185f4c38e60a0b0f858552c142609b30bc585fcc5c226f652bf29725438ce08f9356282324f8ca36a90a02820142f5208150428824a46ef55c9584c18560cf62a14db056d87b6c3e960acb0ae582cac10f617ab05dd8272cbeca6a310f6187d9c3c466ce50b218299c39f236a8bd8adac54de8a1f66b58ac5e343f1a71150fde855f43afa52150ee687d2c2b5a1e3b0fa685b242f521d2d0e14851747a8a0a66b88ac5e343f1a4415290a87d2c3c760abb0f41853f414061dcd05e687d743e9a173d049487b743cd9521584c18560c2b76167b0f618788c2c861cf932d48daa414cd44158bc687e34130609c32fb28590c28f6160d0a6595aa42d761f4d0f4182f346181) (ReplayFast.packedGroup 6 0x16710509824cc3a96084535628f3cc29f208170f6e82f7429e21c170e8487264bbba1bf10e0d87244506d53838538859c42d16098b04318598c28263ed3049987b7417ba084535628705c29f208170e4c853c4bbba1c1b0e8487d2c37e20b2b3fe455a0e130616ed1ebd877cc27e61c630b318552c2f1616430a028f3cc3dba0bdd0a5e8705c3c762f050e4c5120e100209830bd4825042eb208d90540821142c4214050a9c8fd7c2c854f038bc68260c3f46146305318558c10c61c630b318758c2d16154b0bc585fcc7af61f030a3e871f4787216430fa687834100a3cc2b481d040cdc061c55201e82d54392d41038b828568c7eee0b56b701dd80c15725602bb01d980cac077ddd05ab5980e2e0a09450e22947f413865003043382ee42c2e147d3ebe8d67c2d2e166305098294c2aa609330f7985e2c97fa2e870b2a8725aa007673d33be95df42cc60a1305298554c12662e87052a859542d2e1c97043392ff62e0a0bb904dc87b842c2e091717f79cdf439f208171b5482324382e096934b487da43e961611181b547f62e0a09832a7e99cf4cefa577d0b218598c2c1a09330ec6829542caa16970e4b8219c177209b90f708585c122e2fef39be85014ac7954fd843385c1413060bb904dc8585c122e16fd0b218762c2f1608630b3185a2c27e63d7b10a755df627e64b3cb3bec762c2f1608630b3185a2c27e6733cb9bec5c14173208170a248bfbafafb0a551f4f9b5f67e12234136685d5f638fa147d22be595f638c617d2a2bec5e3413061efd057e8b3ca92fb0a8504c290f749391617dbe3e85a8c2b46767d0e4b87954eb79767d8fff99ef4c4fa1e5528ae85f1c3a4e08a705539c694174d627d8fff9e2f428dd7c7d852a941f2b8fb0b6d04545b1f62f1a09832314827f42dfa1f4d0b2187bd439f26ca8a43ec5e34c17a0982a83eddef4ff7a63bd37de5fef63ffe7abd0a375bef6eb7a67bd28ae5def63ffe7bbd055359ef63ffe633d0ec35eef6f57a75bd31de9a374c67a0ba728ae58ef615721fed26de94574837a1646a6ded96f416f575bd847d8551ca2b965bd8b82906f4177209b90afd95af427f571bd84c185a2c4b06098aa0dec5c14a2ba0bb904dc8731c2d8e56bd90a785a2c8aa2098abd5ec725c120e142717818cb0c2ece78bd055c952f2f97b170505dc826e43bee214f0b87552f67e120af30431962f2f17b68dd0b37562f62e0a3e9f1ebd8520cd9a22952b05ec27f42dfa6e28bf9eccb0c7d3e36830a4182bcc4c426128b39ec2bcc3de608630b31857cc967b098b399ecf5ec2905533d852a8741ac67b68dd0e2350cf688521482be9ec503477061d8d1ebd82bcc3de608630b318762c1316359f30948520ae27b08e33a688738ac27b15830a9d82eec297a28bb0e5e538f6c47a1506bb1ed10f429e1563db5628205acc7b168d05798ce9cb47b08630fd199d12947b09830e218290c4a41623d85f0875ec29f608070b038721c130e0847321ec9484887b141305098218c2cc61d9304598298c27e67bdca01edbf74ecba1d550b4b5bf762b0a252123ee8284c75a66744a3eec2e14409d7bddb3a2859547f4d6bdd8bc7878bc4a4173dd853199d1462ed63ddb3a28e97a87bb25d933a25f7767eee1704aeeec560c3b560bab043587d2c299615cb05f58286c3f7615e915798ee12a3bb68dd1c9d58776dcd209e90b4c5fb7637e25edd8e4885fd463dd4edd8b2182c24dc0156dd8e848563437e216f50e488c7bad5bb7e550ba852b7629b60adb0f6d87d2c159615cb059585eac13967f68ba6edb4c4600222d0b26ec82ec3f1944dda52a823e4119231c2b46ec5c142f467e5d372e543762ce217050ed5823ac383631550df853d7612521f4cbbaec29c42ce217050b7a827d42baa0a310df8874242a0a3da10a7887a6438261edd0e318552c79e5555d857987bcc10c616630af985e4c73fd495d8ff185f4c4d41515da06899d14db89415d9b108764afcbb17050a3c82d9adcbb17051ceb91972ecbb49c536e2559769ed20a5505b7519762e0a44ed0b8e8b1ac3f1a15833bce876f4177a14c30a238769c399a094305aa9e17414ea1e82bc2ec2aec2d761ebb0fa58532c1596174b0ed5870ec3e56153b3f829dda2ef3b401d34e29dd14973a3e550a7356e769d120a5504b752e7654765e9d2ece9a512c73b1f8d29e485ab42bd15d9d9aef85c14b28a0a5905aa8f9542ef61e4729f68c3ac128a289f25b48ae4463562fc1128057a761742469d0e2a8d77cad3b0a551f2a9e0728d3b3beb348e8d77cca3a140d1a1d85c14b28a0a5905aa8f9542ef61e4704a29a5145c3e231b398e85344297a1e5304a9856443dba08630e318504c28e61d8b0b79851545c2226670ac6820d413ea51ed19075cc762e0a0a5905aa8f9542ef61e4704a29c32446366eed168d594767caa08e6a28ed99441001791d840085904bfd9691d8b3885c1416aa681d0a038771c2de2164f052c8f95414ea1c2518758b87c7ca21cbd0e4d82a6c128a17b90fa58532c39a2085b0e558596c29221f150faa874c42ba9781d8bbd8791c9d09681d9c1085c1414ea71ed0a3c87d9a803b14751aef92fb2bfdb15410a8a5bfb65c3e30eb25b485344297a24810ac887b7477021c76a5f6c5c1414b26deca9f6c759c3f4e09e7057393552bbdb0a55054b5b7b62e0a09450a3c9fbb2abdb0b5534f6597b63b320b9904bb852dcd3db289f14dd527b611921f68b8f6cabec7ca151ed85388260c13ea36e4bf76c5dec3c8e7584b776c766417320a6718c08719acddb14530ba988a243cd21d95131352bb614e20af304f98218c3ac617e30a0988a242a667a55058485e44296144ed8b8291194136a382134e28bfac2e0a173904a287114148a08790adc851e42f7209e70eb382decbcaa1fd534a28739c2bce156704008260c2ece14e7057387e9c12ce177b38648799c9caa4d5505b485954b58a446d05338766438521ff93500956e4a20229ff05d4853e439f2297b0af68719415926d290ef98ee3415021c630b2185e4438e6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b0b55851ac2ad617ab31798f5ec2be613f304318598c2c660af3050985e2cade62efb1b5482014a3da1f770a78856342fe2080d3e3955bce14e216710fff873e411f214f90adb9b4a4adba14f0b179c29c42ce21fff32ac9c5ccaae61f050e7c823e429f215b7369491dcc29e21d090df8828c4392220a51f7685d441662158d0ac88b9e415e547738a098704c14261e1304318718c2cc61d63057985a2c2896154b09f98212c843155738538859c43ffe7a930a3e87bd4ece64542b8b9c29c42ce21fff04fe9e54c39f21ef53ad19d9ce2cc60a13049987bcc108a36a90ac6820143eee080d0a7885fc4f8e71bf10b588bf0ad8e708010a00829c42ce21f8d04c187ffc2aaa176f3f8982da4fa6616ed0e818f5ec16064f0322a1877cc2cc61c6305098744c29260a530469824cc3de6178b0ea585f4c3cd253490fbb972cc5df61cf90a7c8590c29e23cf30e8487b74f9660a810520871043b4a1eb10e288cfe4628a1f2905f2878943b9a14db056d87d2c15960b2b0bd59cb12f9670b911582572ce100214010538859c4100a51ed0a78856342fe246b9040682a0438421c410492858c4f6661bf10b5882944414a1e8915fd85aaaf6671dab0bd587d2c15961dcb0e4d82b6cdbc60be4be99c500414e2167132ac9e74c16621eb10b5887ec438820a410492822448866150304fe9568cf2a61cf93ad18598c14260933052582114d8fa08050e1c857cc29e208630bf88764c37e217a90ed587d24a8671f4b0ee585082886708010538859c49e060a810f14828849ba67a930a3e87c0c8a86158b0b318258c14261493049985e2c3f262b050bd4853c43e9217f10a1086fc457421dcaa6e9c7c1429f27da311ec8aa0c3e0579d38400850042f1a09830fff9454c3e0a1cf93ca993c0c91a608630af98762cf5a216430f6e82f7413ba1f770fa685b2438fa1f030ac58258c3f2617a90a148788415020a410e208769438a233f8a469c20042802178d04c187ffc3b2616330b4587c0c38fa47a322419018c3eee14290494878842c861f4d0540877cc14821c630e208552c3b4a1c511e7987b7467f1795384c18540c2dfa09fd2ad18590aa2a708010a00829c4df26150304fe9d68cab46166305098744c12660a4b04229b1f4100a1c390fec857cc2fe614f104318758c8d721d9304e98558c150217a90b6c870843e9217d10e2088294124a089123495be4e10021401053885e349e067a930a3e87bd48a861f030b3185a2c2b160a130e89824cc1496086304b1821145d2215f30fc9820143e9a14f1049491ae42f520a810fa487084388209250b1882244414a4693a57185082f527178d04c19fb8cf12608630af98762c2c86140504229eb44126609dd0b3187d3438fa4542bc49c260c2c66168b042287c0c280a1c7d20318590afe2708010a0087ffc2b6e08f904649304cf2266559220985ea49e0614290e14878843eee0a810520871043d621c512709820ac7646142abc89c260c7af62efb0af984fcc280a08630b318512c2f166e13bc688590a9c2708010a0087ffccab244130bd493c0c28521c290f1087ddc15020a410e2087694d8271c510ed05304e17267ee30e318712cf1a1441384c18540c2dfa09fd3ad19568c2cc6164305259e342ffc714010b3887e343d6216b10e2086fc4124a16310f88850842f9216ad04568dd6417a943e385388764c54727ee2b6f1c50043f1a1da50ad28739438821dcd0b189a78e11223636a4f1c7fe45df571e38b8287ffc13721e8ea0f1c58c417a97ee384c18764c2f26345904318598c28261d8b0f798590ca3da5a50a571c9c24179572e38b55826ac3e960acb0a6d856ec2a763d01160089402a9c748e33abe82bf43e0a4362ac71c5c14176a4f62a471c260c3b6a757d057e8d67c2cc609330bc58ed629ec70a5934815dd8e28c60a630ab18718c2cc61d63054585e2c2fe646290bfe58d8ed1ba1d9ea1b1c29c43906359f0b4587a2c2b16166304318718c12c60a330e69857cc39161de30ae987e4c3cb272630b6c82b64d4c60ac90f02879c410617a63a56e9698e7a0275b8b531c7e8c28a64c62b931c5e343e9a08030b64876d4b8c70ad937188720a98c7178d0536821b4100252490bd48232415921e69054082884701d606385aa876ba80c7178d0ec585e2c10c616630b198298c27e65a42a3d1c7fe438527da304228d1642c6617a9043185d64ee457da38eac823643c722f570bd45d68efd86178caad1c5e343b16178b04318598c11c61d9304e98298c27e655c33b115fa8e2e0a1d0515795ba8e2f1a1d8b0bc58218c2cc609d309f98919413b16aa38b82825142a8a1c45052282ee413721617048b95c8c17321d99040b8705c3dc20b552eee93c8c1656172b0fa58532cd2d217eb0a6e857a29e4727010b385dc8e17a61e38ab91c29c49f86702327819d88c2cc60a1305298554c12660a4b23118270c28fa1cf904228daa4100a1c170a789a5a42bea2a910fa58517417d615e9040b8b07c2d2e095525fe5d88e2f2613f31ebd8e0ea8c4709830ac1824cc2f161d4b0b218788c280a3cf3356287b7417ba08170e0b8726438360a1b0fa58532c17d61dbb32a85c08e13061d030b7e827f42a0649c320ae944029f87178d04c182e84fe861d030b7e827f42a0649c30b218762c2f1608630b318238c3b2609d309f99570e3e9a16c90bd4878a4287226050a305270e2f1a09c30e7c91b0c2cc67ec38bc98774c27e61f4d0b64912a4287217a8a361c29c42f1a0a130529824cc149608451b54820143fb21c1704b4853c4d2d215f5154887d2c28ba0beb0af48205c583e0a5d04648fee4f1897f43a78182d54d28609c30a3e873e48a86166305298554c12660a4b25fe8daa42d2e1c173c688ad94d2d208170a2e87d2c17d615e8a2a1c4fcc13163d7b0f815a50e2f1a09832b419a90c2c861d8b0bc58218c2cc61d930b1985a2c27e61f030e3e9690e9eba4482b521c5e342c1a140529c187c0c38fa58430b3185e4c3fa613f30fa6824a42f5217590f1c5610e14e2) (ReplayFast.packedGroup 6 0x8010bc687d14118a14c52674521ee13060a172b8282bdc2b461ff90e148ee042ea61f5304698218c38c616630b1982b4c17161fd31b54859642df230850f1c576ee130608f91cc08794c3aa6086304b185d4c2e6614730ec58252c2c963b8117088763c3e1e3889370953aee2e0a15cf0e6b8568c16aa30eb1de88b87c297a09b90b19853443dba090f2e5dc218c2b222670a65dd92ec11ae1cb90b1b592ee157214b90f075e2ee16aa2970ac5dc2d54eb7168bb8fa6922ee2c8631b90b91542ee5fb61632b05dc718c92b940bb9ed08590c3f220b8b0fc58718c12c61f530b29879a446015b3b8b82824ec2a8a173cb99dc29142e09533b9ebd90862c67717050fff95812fa7768dd054f574ee15e616f30f798218c38c616630af98762c38966c7d22a1524ee14e2167104e1873e43dea5f8d17488712c38c616f30ac6820343c1a250f2974568ee14621631190f528ee3b325348b91dc50042e0a1f8d0fff82e1c143e1f1f3105826d480521db52a05827bc133214850b4282e643b3215b70fbb851243dc215550bb78bc943d1e6adb0b768740c7af60b0304d4876a42be61df304318718c13a617d304ec874e42fa20b31105285aac3d5615ab0fa58532c3d96174b0fe58536c17961e9b36f182f943c4a09250ee6871043e526c12b56dc5c148ee643eb0a7e8540c13fa16fd262d94d6c3a12150505288f684beb6080d0ac682bcc2de608630e31857cc3b167f5b8e259b1f2beb71e8904b5855ac3ad61f4b0a6582b2c3b9608cb0e6d8756cdbc616b4a9adc200414e209832f2d8598c3a261ef30bc58292cb8361643363e870843dea17f30ac68758c3c1a15632eaa5f96e8d720a80af2dc20042ce2178d05f185e4c3ba613f30fa685b24895209d90a1c85f4410d220a50f2085aacefa20830a62dc200414e216710b8285e343f1a09830ac187ac42d625c1b0b318298c17c617930ee984fcc3e9a0bcd0b64912a413b214390be8821a43c820a810418824842fe209f50ff88c87c37e209250448876ac175617ab043585e7c3e9614cb05658572c2a8a1c450e6f8772c39360a5b05ad8286c3cf61ccb056d87eec3dbe14211a509b78cf6661dcd04ef8297caf920b6d04b68577c3d86145f0e4c8777c13861fdf0f748590c387e0b8b0b1f8718c127e1f0b059f8910c297e175f0b5f877fc2b7e16ff05df823fc10fe1d7f0b3f85dfc8c361fbf0edf87afc397e1f3f0a9f8717c145a0b5f057f9046e29fe1f7f04ff825fc37fe147f0faf8708c2abd461b8ac1871fc14fe097f0aaf87dfc38461cff0faf86ffc13fd5c1b8538859c42e0a09830f7985e2c1496164315b28270c3dea145d0ac6820343c1a14f10bf88c87c37e208910ed587d2c2a8a1c45052282cac17d6250f0ba898fae11320be8a1f5d7eac16621eb10b58967ac28fa762b0f8187aa451a6168aacf5c29c42f1a476b3694853c4e9d61c7d2b758598c3fa613f327ae874e2add708010a0085e3429261ef30bc58752c651256a90ac882e443e9a17f30eb18558cfed574eb8400850048a861f030b3185a2c29260863194487e8c2b220b913fb5c2a0414821c41190f85d2c39221f4b256251dae2ce217050fc68260c2b0617f104fa8c87c37e209250b18822443b560bab0bd5821ac3e9614cb05658572c2a8a1c450ee58726c14b60b5b043d8286c3cf61ccb056d87eec284234a13d9982f242e6a1dcd0ad695f2416da096d0f61872643dd2586b22a18598c3de6178b3d28561ae2f1a1fbd0e3e87d342be613f304318598cf2d15fab8400829c42f1a09830fff9972cec567b2b04318244c3b261d330ed982bcc2a16168b0f81871f42aba5aab0a7891ae413ea08250ac6824542c1a16950aca8590c1716178b0e318598c14160a6309f982a043e9a1e290f3656aae10021d090f0685634cc161dab05d585eac3e9614cb05658772c2d56082b0e6582b6c414a6de30518858c4643e1c210e288768428520869056485d6415021e3932be8518af6570a710bc68260c2be61d8b3d688590c2c1a09dd0fa685b2438fa45430f818598c3d161ef305258718c2b1a25050ae9853c413b21d090be89982c774220a4bb15c200414e216710bc6851f43dea45430f818598c2d16158b0e8987bcc1496086304b1856345d221fa305e9857cc38161f930f0687d3429e215ad049485fc48d7208690f1c82a043e920b590e1087a9414121e6d0b0887b74eb960a510df88c87c3b5609250b18950caeb97175111e194372cb9708010f54856a4f596147d0f7a9150c3e0616630b4587bcc10c6158d0bf182f4c3c1a1d390b10852c2f59708010bc68260ce19608630fd182f4c2be61d8b3d68874e42c8609dd0b1087d3415021c7d0f2087c0cdc6209d8b865c29c42ce217050fff876cc15e6150b0b4587c0c3f7a1c7d0aae9252c2e9608cb0e6587d2c29960acb0e2285aac2ad617ab1052828c437e21d090528853c43d1209f513d25252e14e21f8d04c185c34a09616430f11858342b1a09f50a7887424628a660b0ed582eac2f561f4b0a6582b2c3b9616ab0aad8236c29760adb36f188294161a14b50b5a873543c06156d05f25412e10021401053885c142f1a1f8d05c585e2c38c616630ff185f4c14c613f30e9c87d342c4215ad0540852c4148216410aa0874243c1a0b090e2085c54628a1da50e2885bd43f3e16df04ef8577ccc161dab05d585eac3e9614cb05658291417d60a5b041582b6c3b421dcd0f1282f9438be09d5045682cb410be15e905af82f7c3e321eff041f823fc387e163f0a9f85cfc297e16bf0adf82efc10fe167f0bbf853fcf2161d5f0a9a8237c2ffe13ff0aff827fc15fe175f0fbf851b4aa17097f052f871fcd909790b8bc6855fc3cfe1c7f0fbf87efc15fe1dbf0eff87afc2ebe1cbf0a3687cfc14bd660b8b3885c1437e20a310e48877e4414a24f11f765882e3ffe15550bb79702e5e0632c31ebd9f5f42905540b8fff826d43b6a09ef0f70829c42ce217050fff9c78c3c8a09450e22829142aaa6c730bb785d2c11961ccb0fa58532c1596)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f105188829416621f350e9a82bb4285260370ac885d442e5614cb0e35854242dea158d05798218c17a61c8b2d18580de641e71570431829ac15e60acb0ac68796c3e7616f5047e87752b7af14010b3887e343b960b2b0a3585c6c14b60b5b059d823f4a9ae25850ee68736c15b614cb0565853ac143617ab30ee85d442b221c5105288710411525a3b0df882904fd4620a50bf8854243dd20b310b7a8508447b209c5043182b8c3b663174aa6bc50042e1a15ad0b0198d5c2e4a67570ba88724413d21ff50b4c8839414361fb10a658aa94756567578ac88714414a21551190f968ece2ae0b31105258d5e2ce2170d0b1882244414a1751059885ac42b2271570df887fd44a1e49578e9a87752e2af0a710bc685fc4bf2e1508bf2bc29c42ce2178d0fc68560cfd721ec30add876ec17761fbb0fa58532c159615cb0595851ac14360adb0435987743b9a17510ad68564438a20a512d1d86fc4414a15090bf882cc4bf2f16f511ec8218c15e629950ac687d343c1a2032adcbc50043f1a15830f6e858f4107a143d2e4b85d2c11961ccb04e587d2c29960acb0ae582cac2d5609db043d8286c1136155b0a5d85eac17761edb0f618773416fa36790b1187e943d4215a10f5885d44293220a53e4bc5ba44eb15c9784009945c2aca297b0b32876a42be613f30bf98218c2cc61d6305b182bcc2f161563298b9f19c38421eb10e2882a04414a17d1051882b04c2ce16110ba854c5e3f1a15830b5587aac3e9614cb0a6d856ec28f67628b28bc59c43f1a15832dd38218c13a60af32e0b85aac3d561f4b0a65876ac12d614db0add851ec3b9a1ec305be8dd442c461bf10b7a85ac414a227a50f445705e28020a710b3885e343f1a7c670b4087ac438a220a50be8828c4c2ce6ae70ee697e3429b61cdb056d87d2c29960acb0bb582fac2e360a5b043d820ac2ad60a1b0aad8236c297617ab0fe485c943c061bf117c2874243d1228c50406824d42b1a775d0b7a8f68413ea1dfd0b11853c43f7a0a1304ec8598c2d92266eb573c29c42ce2158305e69cd9c3e9609db043d91d9c3d861dbb0fdd8532c2b96156b043586fc43a121e890406856343dea09f51aac853c4155215a905098eb4cdd4d476784e182df42c4635590f6a92a22e6cf0a710b388560c3b56096b0add86fc43d861d090f448270c101a35590ac682aa42b5209f519009ba9ac2cf16710fc68560c1656172b0fa58532c3b56096b0a6d856ec28f61bf10ee687b0c3d120b7d040696dd2f8cf14010fc687104112248670bf482fa4179208990ee68e1ec2ea148678fc682fac10361f4b0f65876ac3e36095b0a6d822ec2b761c7b1a108d9e43b995ba78a0085e343f461ee30a39857cc3b1667453c9387d2c3b960b2b0b5585dac17d678a704e197e34179a1f4d04949ba9c3882163105929a78add4f08010e1087ac438a20a81105285d4415921dc50be885844441e0868b153c50042ce20b311052828c42c621bf10e2087424384214b0bc53c50042ce2178d0fc68260cf5a216430b06877f43e9a0bcd0ee69519439b60adb044c87c6429960acb0ba8820ac2f5608910e488710437e21c210f588742410a21da10f9285152f24f178d0fc68260c2b0614db0add877343d860bcd04e190d12dc4f1dfd0b215389e2f1a7c27043187e8c17a615f333a291e24156609630ac58720cf1525588be13c5e341166168b0a418720c13fa1c7d0fa685fcc3ac6156333a28539411ca1dc53e185009e65f64dc9133d57f1e2b461fed05da9f1f456de2520b3e3c50042e0a1f8d0ac185194ed8e0b9d0bce89494382a144905aa96cec51860a450a3c8532c2a7608cb05e5871ac28b6165b0bad85cec159609ab0b4d85f94544a2f5ebb63ca7144e4258bb18678f954997640872ba39331c38aa4b69118d9f5a468820a5504bb5331e8e0e1f850e4287a14930e7307380382ddc3aee141704fd8531c3c6e28f9129082d5445f216111ccf55d1e3fd2170530a387154ed0a399f170f88c6c297a16110a68872f413721edd0ac885174e28e49472ca3829542bad59479dc0882e473014947852a852dae28f0a550f875451e14aa0a4eb0a3c29c42e0a0983238387e14390a1e8524c39d11c2af216f70e9b82d5461d608c91ccf852f4137216110f6e8243cd1f61f68ba23c29c42e0a098305aa8c3acc8f6399f0e5e8b87c297a09b90b088517429a21edd1d7c8a7e42b2253870eba82dd43eea096f058a8810410a95387b2c39d61cbb7639810b43928f4440a1e52bac3c7becf30e1536b2c3c57ec15ee798792908ee047fa61c12a4c3c5c1413060afb0b6b870dc2bae08d70bab85d1c39ae0bd70feb82f9c2c6e252105aa8c3ac28261c1305098784c297a09b904318718c2cc61d630f6e8535c2896154b09f98212cf1a26c7d1e798590a810f0b553eb48c3ac96d23441125185d5c2b321f56a383dffec900e730729839c01c3aed7307b803851daa60f170505aa9f5a461d64b691a20826e416ee08f70f1b82d54fad230eb323d8e67c96d21cbd1a208584428ba09770a0b873dc10ee09fb0a6387edc51f239810ad1823e4f2261e5304a98754c45f208630e318258c2be61d8b04a585bcc3d16164b210c8ba1a900f1f573803c2d54fad230eb25b48d102fff717050ff493aecfdf616d70e1b8575c11ae175705eb87f5c17ce1637047c82d5461d615a30a5e826e43dba14d70ffc821142c661e3304318718c2be61d8b0e259b1f4f1a27ad0bf7dc5c142f1a0983287d82d5461d6647b1ccf872f45c3e14bd04dc8584428ba14d10f6e8ebe453f21591247d876743d6e080f05478cae447ca68fb905c8989a91f7637b2a3d87beaa1f70a710b828260c3aea0b750e8f8568c16aa30eb0ac68b87c297a09b90579853443dba5cbb0a4758dee2e0a0b5518758e67c397a2e1f0a5e826e42c22145d0a6887b7475f229f90ac8991eca8f614b70ff3824dc2a6e17b70ffc870a4770215a3257688a243ea614d31f84949ee10c61c6304b185a2c28961df305c582d2ca675547baedd921eac8f7) (ReplayFast.packedGroup 6 0x154b0ea58572c2c661c630b319857e10d61c13040998a9cf4a96e5fa05d8260a9cbf167104c18560c17561c6b0edd86fc43d860a310e48854243c4616f50b218a5642b196c5f853885c143a1214f105098598c27e63d7b23b99ee0290bf0a710ac19a47c8b3e173d2d9d9487c3c7614cb0e8485ac43e9609eb0bf5876ec28f614f104b5875a428261e131de098e7410c61d630f6182bcc109625dea2cfc59c42b061edd2e4f8532c17561f6b04f585fac3b76147b0eb482fa4a8ca639d0e4882f3437e240c90e848218c15e6158d0b7a8f6842c4634f0ae4fc5c142e56156b0aad858ec12761751044887244388a09b90b87870a495da158d2917859c42b061bf1190f876ac3f56086b0f5887d2c3d9615cb0bb582fac3bd61fbb0eb49519477fe0bcd0f618788c6e723da10f9287e444611691f8b8285644f43e14cb2d9d87b741372170f0e148ee0445124aed0fa9949ec29a57a1f846582eac13d617eb37348aa8aa43f16710b9e96cec57ee14cb0e4896a22983f080136f7822dc173208c926099ab144bb22efb0bd4871a42c661e330499854cc3c4208630e318598c3ac60a810e69857cc3b16094b0ae98712c131609f30f209086463856def8b8282da4cdde1e770ecc8e1bc108a2efb0b19878cc2a6608630e318758c2be61d8b04a58712c13e642193dc059bbe2ce217050bc687e34130615830ff48bc9463021c45052285c3c98de16ab0f55826ac3e9614cb056585d2c3b56096b0e0d8536c2b76167b0e35851ec3e56153b28b787d7429ba163d30ee877343d8617510ad68788c4d220a5124478203437e215090b7a8563415e616f304318718c2be61d8b0e258e9c2a2df16710fc68560c2e7a1edd041e850f43b9a1ec305e68270c16fa37510df885ac414a21e8926e78203415e6086313f78fb4a98df16710fc68560ce49e086305799ad3c855e1c51052885544911e79af27a79b6bc3b9a083d0b9e96cec3c7614cb0fa582eac38d61dbb0eed859ec37e255b70a8485fd43d856daf8a6d8736c3e9614cb05f598facb67579af8a0087e34119a4eaf05e4871042e9625850fa58226417d60be8a757c5fa466c6143d243359abe2ce20b2b0b9587d2c2996174b0ed585fac876e1bf0a157c59c43f1a71cf04669dcbc1656172b045587d2c299615cb0ba5876ac12d617eb0e9d90edc37e2173d0b5887b749b9d772f8a00859c42b061751044887244a25e1f4b0ba5876ac12d615bb0e2086fc43d623bc10f449373c3d86080d0f6e82df42b1a5b3b0b7a8c0c2a25f167105f58276c3c76087b0b9e87b74287a622f04658732c29960acb0ab585eac37e2522f8b589373ac45f16710ac19f19c3d6220a537e78532c17561dbb0df887b0c9b9e1d6b05b582b2c3d96149b0ead872ec3c367876b7e7c59c42b06170d0ab58556c11b614bb0f019373c37e20b0d0435872d42b960ad50a6a87eec46b14dcf8538874243d12080d0ac68f68413ea16fd3294853c2e39f14010b3887e34e91e4f4f0ba88224439221c410f588aa943b9a14db0e6d82b6c3e9614cb056585dac17d6171b052d820ac2ad60a1b2d9d85eaca8ca17250f8c86fc43b421d090f44824d4101a158d1ed085bf4eeb94f4f8fc682cac11561f4b0ae58536c3a762344b5a7c59c43f1a145d0fae853742c7a7e572deb87d2c2e961dab0e0d8536c2cf661dd0ee6856b498ee26910df8820342fe20a310ac6882942dea0b310e9a85424c06e7a4f8e35856442996172b0ba85c93e2f1a1f8d04c187e8c3dc6141305e9851cc2be61d8b1ebd9ee3c3e9a0bcd20c78517429ba163d3f2b8788cb7ae16430fa585d2c29b61dcd263b8580c92757b8f8538824a413fa1d39059888294f65617d10518858c4911e1ef50a3e9150c2cc61d130f79961242b1a1f4b0f0682cacd5ba14f0a0c7c50043f1a508f1052858c4911e748f0e208aa943b9a14db0e6d87d2c29960b2b0bb582facb6761edd2fc68270cf14d748f8fc68232c139614cb0ae596cec3db62080a447c714414a25a3aa847c59c416621eb10b5890c3c37e2321f0ed582eac11221f4b0a6582cac2ed60beb2d9d85d4411325464a187c200428020a710bf88724429e223d90ac882e442ea20a810595829044109710f8b8285124b5ee6a0f2b0795fdccc1e1eb718c082ddaac1f2f252a075983eafee70f704bb8c604296d6a0f840085e343e8a08c50517854bc3d5e1fcf0ff682ed475061d64aa07c260c132e1797054b8285c3c2e1d570ff682ed465863f090e418520c15e6147d0b7e8d882afef0801053885e34130666f70f4e8567438861c9f0eb787fb4176a360733a29fbdcebef1dc505408729411ca08b30e598218c2cc614130a3987bcc62463f40bf7bc539411661cb304318598c28266830b37bdc3dcb78a0bb50a7756bde2f1a09830b5e87af42b7a159f050787fb43e062f250b4587a2c131e08630e3182f4c2ba61e39055482b62e1ef577737bb8c6043aee1fb72fe3873dadeef17b7055b82ed4c77957778b3885c143f1a15832de282ed43a3e1cf70f0785edc5e4a1d8f0e2282914cd6e1e3b049d854ec3a761f4b0a6582b2c2b96174b0ed5825ac38361f1b04ad8536c3bb608bb0add859ec38d617eb0aed851ec135608ab375b9eedc3d8678770ee69fb7498ef14010b5882944414a2aa513d05e1de280216710fc682334876e367905be86fc43f4a15a10b1185ac414a2475110529f25c2ea17bb78b38850f4ab6e43b70df885ac414a233c0a1dbc500414621c91105285fa43d6224d2aadbc59c43f1a1dcd29e48580c4d22150d0df8828c4392220a50ba887cd473c56eb78a2e87d7429ba35652a9b59ade2ce2178d0fc68560cb72e173d0a2e87d7429ba55370b5587aac13561f4b0a6582b2c2e961dab0e0d8536c2b76167b0e3587cacc3ba1dcd0f6185d442b5a26910e2882944101a5a3b0df8854242dea158d057987bcc10c616630fd1857cc2f26674521e68833aaa6f16710fc69f95c3c465bd70fa585d2c3b561c1b0a6d8776c2cf661dd0ee6856b42c06269104068543437e2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8d1f8082b2c399617cb04d585a6c4cbe3291059587d2c3b561bf1051887244414a1eb10e2082494284215e50456886433c4308010538859c42e0a09836560877dc2cde7fbd626085fe43e0a1485179285c3c3ff208050a02879dcf4fe3da10ac682035ed8290210b768f5ec3a0615f309f993c0c148a08630b318244c28960a130bc5853c42c8617f1235c8b1941502145d0e10a7f0437e21dab05d585eac3e9614cb056585aac3996d9c0c810c29c48ee6fb8132ac853c42fe246b963e0a7f062d620a510f44825ac2ad61f4b0a6582cac2d5608cb5f6085d438f8314010b3887e342b06733b0df8876ac175617ab043587d2c29960acb0ae582cac2d560beb0e6582b6c3f76265f5f6085d4438a2488f0e20882941662a9c16ce087d7429ba33810ee687b0c2c06250eece0d6cec107a143d3e336a70628021f8d0e9e824f42fd208ad04108fc8c8866156d3ca98270c4a1dbec18a008584411220a090e2085f443d6220a4fb60c22dc119279132209b9b0610020a71260993c0c8ee6fb8132ac85ea429e21e213f2d72b06ed8e0b551e808536c15b61edb256e87d2c159615cb0ee5858ac165616ab0bb58726c14b617ab04e5ad30639a27fe31052828c42c620990e260c20043bee166f3fde946fc2ddafb41045b82e6411f208c935628d1644bb21c690b19878cc2f5208630e318788428a6151304a98712c15027a853c68879048d720969050c9032438fa3158fda0c2da4e67608010b82bd9043cee1d9904dc85c3c38525f496aa08218c3f4614130a2985d4c17a61d8b1144879a414424a3b0540824cc159277c8eaa0c764c2c66168b0bd48211439f208d93ca987c0bb28308012adc92bb5028217a90f06945a41592158d0b1087bd41502795327816050614e247732576853c413ea14f90ac68daa47eb266ecfb20c50042e0a1f8d0ff48bc942e1edc41049e825b4147a143d1f808fc8c15961ccb04d58997cf8ce66af0e2285a043d621c510e84b91042c229040ee20c5c14a8fee3810e8485ac42a0a0a5172208584411229040f220c7e342ea20b2b0b9587cac3e9614cb056585d2c29b617eb04d5931dc2fd208ad0ee66410610021401053891dcc29e209f50a7cbee04141246b90be8882942d561f4b0ba5825ac38821e890e10820346fa60a80fdc0c244c2a26171304318718c3ac615f30ec58252c2de61e8b0f2590863c7030a710b828560cfdfe1dab05d585eac10d61f4b0a6582b2c2b961c45059585aac28d60beb0e4d8296c1676087b050d8556c11b614bb0f3d8732c15b61fbb132f91dcde2021e230f219e9fd590216110aa88224439221e99190f850a43d6220a50be8b2a0439f21ef50a3e85634101a1e0d0551853c429fa0a091d549150b950309830b218762c1716178b04318718c2cc609130ec9876cc2a1617d3053184fcd3101ac818a0087e342ea217e90e289223c115a1c4110528fc8c11fa08210ab695f2417a9988184008500414e2178d0fc68560c3ffe16110aa88224439221e990b4c8c87c16da16e90e10856843b9a0a8105e687cb4159246b90fa68557410d2085f0a789b4a413fa0b5f0aa0874e43dfe1c5f0e8a82c2411fe1f9f0b6f8277c2bbe0bdf041f870fc2c7e153f0b9f852fc2d7e15bf05df821fc2cfe790b0bbf8757c29fe08a3046f85ffc27fe15ff04ff82bfc2ebe1f7f0f4a9542be20314010fc68560c2e1a1ec305868270cbdbab6010aa8822443d32321f05b687ac42b42f6018f0185ad36c031401053885e343f1a09830ac187ffc2ea20be90bf48564438a2488f0b8c822b4388220a51f9182084166215ad0ab6875b4b0d65d3b20ff853c413ea14f90ac6858342c865c1b0ec582e2cdd46166304318718c3fe20a6309f9876cc2a161f0b0bcf922a4879a1f4d0bee8737c2d2a145f0baf87b7c14be1dff04ef85bfc2bbe08ff0eef875fc3fbe461b0e1f87efc2c7e1dbf049f87afc167e1cbf0a5f87cfc2d7e153f0adf8717c177e0a2d043f82d7c2cfe0aff208d85dfa83ff437f04c15fbfe2ce217050df885fc414621c910e22829c42f1a098323b9853c43c1a557f247f8563415e61ef33d3f8218c2cc61d830b7e857cc7da6454304ee9562291ff09830ac185bd43dea660b1f769e55416621eb10a35871ac3e9614cb0add85cac3d8617510b11856443f7a437f99449d3ac112616fd0e3182e2c2c85557f8ac18788c3c867a7f0ac685bd43dea3eed272f851ac2cd614cb0fa587b2c3d561e7b0ba58206c876e593ebd3fc260c15e616f30f798218c38c616630af98762c38961643363e851f48a85547f8b3885c143f1a15830a2e87d743a7a14dd1f918fc042b5a0b6d0ab682b2c399609ab132f82cac2e561c450fa58532c98ee1dab0e0d856ec2cf64ca90e3586fc4c3ba1ec3055185644911e080d10529397c16621cf938ab546fe2ce21705260f87de42d0a08f90e7c853e4116e6d293b6f8bc9463021c450b879b0fcd8be4a3f0fae853749cbe14cb0b9587aac14361e7b279f86fc414621c912c9f882942ea216f50598856442b1a2341190753cfe130615830bd5821ac159615cb0e6587eec3d861e230b218762c2f1608630b3185a2c14c613f321e68f5ecf2a67da30f81564fe3f1a1583051887244414a15090a35829ac3e960acb0a6d856ec3cb61f3b0ee687b0c11fa49571348528fe2ce25b3b0a6582eac9cbe1bf10bfa9d77ad87f0a710f6e858f4107a143d37ef85634b7be1d090a788f684142647730b7e8598c16064542b7efc2bcc2de608630e31857cc3b167f5b1f6956f7e2b1a16f53aef876ac2f561f4b056585aac39967c670e2890abaebbf16710df8828c4392215090a35871ac3cd61f4b0a658572c12d614db0add824ec14f6516ebb6fc5c142b061e77242f853749ebe1edd0b1e8a27c1372170f0e1492bb42b1a6e5f0f1185bf43d8629d30b91856ec3f7608630aa58752c3e9615cb0b198718c2cc616ab30af53d7e2e0a1583362f9397c29961eab04dc85c3c38524aed0ac69b97c3c460bdd0b7e87b0cfd7229d30b9187eec10c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb1055a7a346124a41e2d468c7fe43852c850c468c5c15fea21c4f0ed78275c619e0ab904a282ee53c41ff518b3885c142b06a45105bc85de42de21ef10ea185d0c15ae094f055c82d54289232f90f7b8bc942a1ecb510e3b87665aca1cb518a0085c358aa2151d1e808536c39b61edb0fa58532c2b960b2b05ad8286c2ab608db0a5d8272c39a21ff51b9287104124a1dc1107271546280217050fc685c3496d2219f170f88c6c52e214d10e4d82a6c38a21f4b0a6585d2c2cb6175b0e1d871044cbe1ff50aa2824943b821cbd0bea852b42db9d6518a0085c143f1a170d0ffc870a52f220b374a2892da4433e2e1f118d8a5c4112214d10e4d856443e96174b04ad87d6c1176e0a11d4487104161a0b310aa2876942d6a14bd0bb68780b28a316ed7228f6504be91a4518b8285ce4128a154505dc826e58f220b556560bbe4390a3e0a12576878343f22158d114487bd4dcbe086305eeb550477023d7b4fc8c857c3ea5ef9184478775c2aee1bf70ecca5e44f4c61cb6cbc8c23e4119279136d5071e479582088f0eeb86fdcc0c6b3910e5b82e6411f208c93c89aea8367234add1e80957b3272308f90464aea83472314010b388739c2ace177b0f238e00c5ae215e71c1082d54d11232850a8e828747a02682913f082ae429b61cdb056d87b6c95ba1f4b0a6582b2c2b961c670b1582cac14b60b5b0a1d878ec2a56155b046d858ec297617ab04e582e645d461cd10a68858442b2257e90a008560c2e1a0a676a488c18c47e6145d05118790c1386142317048710413221da50a2882a842fe20b0d0b5a9b4a43c0622b13fe88218c2cceb4918f298e603a92314010ac185c343dba1c3d0f118790c29461f231e84871043ca209250f88877043a121ff512d888394ffa21e671dc0942ec6d51bf118ac2a3443be2308e30e718218c2cc614131290988c3ee230ab977086dc463d0a158512908504c142608630b3185a2c289613f355888b1bc2905ab11f88885e33962317550bc68b30d62222566e988c7ffc28de15e10a1b68c4628260a1304318598c2d1613f31637bb446290661290e41734474022515cc688c5e343d0a25210a098704c142608630e318598c3c16168b0a25855cc3ce613f30baab4445e2231efd5888e04443e99d1118fff8520d82222cc30a0e70446ae52178cc088c260c15fa61290b218717456c9ee11c308894854c21ce118ec58212c10c61d6305798784c4a423682d308ca59c7af67f3cc308c284c3c2616630eb184fcc6b3e577d0425984a314231e5576087c84628260a130f098218c2cc61d630b4584fcc10962c6f0e41921f42905ec11fa0889484e7122f0316377d0462f1a141305098218c2cc608b3053184fcc51062c6f2568760462e0a1fff052c851bb502325216408c284c449e5e30f808c29bc2bc20a36e808c7b8414dd9011ae3e87e33c02316b11de068046170a643ce008c78841501801190a785a2c3d1608630e3182f4c2be61d8b0e259b1f41271b7e185da9e693afc31fff79f065f8628260a1304318598d0fc31d930531aef8627e663dcedf0c5e34130615030e3e851f4b1a21f4cf9f0ccbe4381db3e18e2a9c8eba7c308010bc6876242b0a25210a098284c3c2608630b318758c3a6608b3047982bcc2d160a6309f98212c58de14830e4191e24703e1f4d0e36875942a821424e4f0c5c143ffe155949d0b698519c2176f0adb823e4558a143705cc82325e5c20bb50a3785554384a6d450ff2857942dda1da50522826e5f0c21e8f0a68873447222daa10a4887ddc14a2321ef970c5c143ffedce10a3785554da8a09b90f47bb9842dda74dcee70dcf74887a16630f7985e2cb1098ce18b82ab985f1c21c550eaa856bc176a5bc50fdc8575bf1c330cf70708ab1413ae15d705da9009c2dda9da15870c853da1c3168b20c48262bc1c31ca96db082ed43fdaef610a5b8d9dd9ec24026f7b0c23e41732c7a0e7b0c5c14388a0a4504dcb9d857ac224a2f3b0f1e84c90a08f933a2854dc635e1fa2edb0c5c14116e15af047c82e64119236770e22829141372170f201385bb5b5421e775eb0e358429a21cd11c888294438a28460c6b0c50041656172b0f9587d2c29960acb0ba5876ac3dd61c1b04ad8536c117615bb0e35826ac654a15690e208968c3d621c51155288504287a14991f91856846cf1ee61e8309f8c35cc3146505aa8c33d8742b661a3448becc7a0214db0f6d87d2c2b960b2b04e5915a3b4c31fff0f4f82edc11de08f90eaa8ab14146e0b990464b1e8414de6d450b8288444384a16ed0af287694148a09b90ac7b6a8429eef8610a688734472220a514230c5244643df861859585cac3e561f4b0a6582b2c2e961dab0e35826ac85d1d06184008853c7e9e168b0f458262c2f5208630e318598c3c421fa30a298734c3b1609530ae9824cc15021e41226e71e86176a1fed324299d143f46146304318718c2d16334b0e418853ceec61482c9d0c705414aa89a166d070e862e0a1fb965607f686176a3cc71637a8a833b4317050fdc826e429adcda1d4d0a968428ca3705656082d54113a6708d2d0fa684798e32c312228b1bc39066d7d0a417a686176a2444d4d0c5c1593431fb9051b626862e0a1ca96f5082edc173208f904649a8e4f226a2a105daaea83bd431fff475097f1c28de30cf4f1063a8628cacac10fff856dc173208f904649c78cf226a2a15d50d104d5541daa18e1487fe468b217a8d550c260ccab2e6c13d49878343b061ef53d3f85633454332c310a770a8616d24add0a0087e343ffe2f250f47b3c843a1216b1705087ddc7e020a510565853443996142b04d585a6c10762e1f1052858c438821da50ed08579416da1e250e4e7828614e21d990e1487fe5de422efb1ebd853e44065ef21a576a05045611cf218fff9cced2a421f770ecc870a43ff2b3210fa582cac393614d114b8856442dda2289043182bcdaa823f08d990c59c43f1a174b0ed587bac37e27f690eb4872442e562e1f0a65871ac2fd61c3b2f6e82fa4165a0adcca90c50042ce2) (ReplayFast.packedGroup 6 0xb555c44a2a2410ce8789ddc48278428cdbb899942b26242bce1ce70a338791d531214010a6d8736c15b61edb0fa58532c159615cb05958726c3c76089b0bd58272d2b12094f0ed287ed46f8195898a0087e34619e2ea30a5e92da429a21f6d0fda87a8410c9a9898ab3aea2393131ce70f238579c28ce15675d44850042e0a14db0f6d92b743e9615cb04a2855143b720b2b0bb5873ac39361e3b04e5872f429a21cd10ef285f04b411ba89847387ed4fad26709118d8c33c4a018a89855cbb22525120a552e0564a262cce0a551f848bc0c7d3e0af3339e8218c3b168488f644c948414261e1364088598c3ac6166709f98d67caefa084b4244d21f4ffa21e66dc44c50042e0a1f8d0a2487b842e7215450e2287ee4177209b96784855243a920b490b8b82e5c2aae16170bf3aa044dc05cf09c084a5c242b1e0a3775848583b2e1387090eeb8223dd6121bf6c384c71d5661217d70ffb8723dd613c8111290829545e063d7b51506cc279a128d0912908284c3c2616630eb184fcc6b3e577d0425978c490fa0af6e684c2b5dace18d09e560859c42b0617790b7887bc43a8617430f7b8543d96a21c770ecc870a52f222d9f059bb84242dda3d7b4fc89bfb3c2133f4f1fd7823642f5181098a00859c42ba21dd104f8857c43b4e1e8105788249c38eacbb0eb04fc8445e4a1c8ef304fc8445e4a150ee304cd59c3f1986098b8285ce43f720bb904dcbc82413ae1df754089fef3e413cd110a6ba9025e4222520f104c5c155012e409520485d9c28ce1e5568708bc0cb9a22c6f0b9c876e429061c8323148599bc8131ca930be690262e0a17390fdc82ee53b4209d7046b87955fb41a8098ac28948428260a1304318598c2d1613f34ff885c142ece1fb93e5e8f5ec13ad9ff18f2ab3445e4222c6f15b7a76842e0a1e670b5c8599bcfe314010fff85e043f02158705c38511c3e0e83f10a83879542ef632f91792877ec37f61cb9790889485fb4183f185aa85dec3dc21c7550e892a13dbe309b505da829556be18df18aa282915bde1b5f18b8287e342b061fff457885b343d9a0b9d0bce8217439860ac30ac38729c3e3e14cd0b7387bbc10de1ee10f22825142a8a0a450fdcb7bc617729ef185aa822f43c76093b0a9d874ec3e9614cb05658572c2e961dab05e5878ac3ed6165b29e4826ac2d3608ab5a6062bc62e0af1b104c4872143d0a158505c289484111a148d0a098704c14261e1304318718c2cc61d630ec98794c3a661db30b458512c3ea617d30f99871cc2a960a6309f98212d7ee290f17078a5dc4708990f1cbb88e00bc1e317054bb8826e46aa6d7710b876fdc62e0a1fff0f7387ee4177209b90a1b8703c3d1ed771b63ebcdc32ee31705052c82d5526e29d710e738cbe45e4a1ff70e479b1f5e6e21fb90beb7cdc62f1a09834bd89150b26e314010bc087e04288e177b117892a143dc2a1d0ceb8f95c43dc215670f2382d9c10ce2d710af389f84d111e571fd38aa5c42ace1e4705b38219c5ae215e719429a22352e317056338b45c4f092a9a148b8745c6558a17e6c8b8c50042ce2d6710ae8877443e8e09271052822742d5615ab0fa587b2c29b61e9b14b8759c62e0a1fb905dcb0e843badc6718b8287ee415adfa718b388560c7af6f47105bc85de43b8e171704278273c2de21ef10ea185d0c2ace094f197c8bc9596a21ef70a87871dcd8fa1c29175c7d1c6280216716fd88791c16ce086716b88579cd1123d010a6d82b6c3db64add0fa582b2c2b961c67059585eac13961cd10a688584464e257e9053377ec62f1a098353d88cbe45e4a15f705879b1f43e0697b18e3e851f4d175a7b18a00859c5876208410ae8877443b4e1e810578b2ec6414a1eab04d59cb8c29960acb0f1587cacee09c3b18b82bb6c4177209b90dfbb26c4111dedb18b82ae6c4177209b961d08260c2c1e158f363e87c0c38fa147d245d8ae8b7363170505dc826e42c2e091764d8db1f5b7c21f02f8d8c50042e0a1f8d0fffb9ac42a921d4905a4873ec168e171705cb8295c2aae08670e4b8ab142fce0ab9052c9aa8bcd6314010fc687ffd7e620ac50b6287b143c0e08270427824bc115e16af05b385f3c385e1705052c851243dc20b5518678579439360a9b0b4d87d2c29960acb0ed58596c3e56153b197c8bc942e721fb90afb82c3c3dae80b10b76b82c42cee1ff90ecca5e443852e450f058d3c8c3e6e0b9949c8602c6b4d232650e5e6fcc62e0a1fff659887a7c170e16a70e678287c28de09ef0f7385ce43c8a09450fdc82ee4286e1c0f59f087b858542dea0e598e8e4520620ba10f7085c142a0e1c270e2785ebc3b5e0a6f74d0872a415721e4504a285514388a0a45043882ee4137235530a3885c3c2ec2166114c685d2c11961ccb04e587d2c29960acb0ae585c6c3fb61e3b043d855ac29d60a1b044d8556c11b614bb0f3d85eac17761edb7d189a944290a1d990f3b945bd0c63145d11c67e8c62dda901132ac8521417321d99045b879dda462b231849e8bef3a4631f8d0ac1b30c5b86208bd05968537498920a9cee18c7e34287a342104b6bd803986316710ac185c34101a9831045e87b74287a1ec305868270c2d126fdf26e7660c63f1a15830a2e82cb429ba17250f618788c64e990319c10850042ce215835ce8823d429ea1cf5054385c9c2a3e0b430bd782bbd67a20a1d1e808536c39b61edb0fa58532c2b960a5b0aad852ec13962ef10e20876946ba5b3d18b82825142a8a0b5525b4850043f1a231b14b8872f4297a1c9b054d87d2c2996174b04ad8596c5de2375f0e20877343b4a176d045a6e746558a14010b38bbb4535a21c1105088511c2a0e22f105aa87d4543a30b2b0f9587d2c159614db0b4d8f40452e1eed18a00859c42ba21dd10ed38709c124e20a50b55856ac3e961ecb0a6d87a6c7a0278bacd68c5c143f1a15834468876f4177a17bd0a61877bc14de0a37055c82514177209b90b078563d93c20b5505b4b934415963f010a7b8766551a1e4d18a008732c3cb61d5b7468871043b4a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6a90e9e824f52dd216f50f7a827d43e1ac11905c585e2c10961c630b318758c11260a630f09853c43a12c5190df89982c14621c91059885424f49e0888e28cc50043b560bab0bd587d2c29960acb059585aac14361ccb21e69ba9c38825a3b0448a31a3823314010fc68260c2b06170d0b218788d28321dab05d585eac10d61f4b0a6582b2c2b9616ab05f5821ec1436155b046d8732c15b61fbb0f618588c3f7a172d0ee682db498ee1d6d0ab687a64161a15910aa8871442d6a17e90e2082cc43e920a416af4650662ce21f8d0ac1a7fa42e9608cb0e658272c3e9614cb05658572c28d6087b050d82eec3db61ec32f6e8588c37e2172d05288a53c3b999fe98b388560d33d2c5e90fa5856ec3d86bbe90ba8b91042e561bf10a65871acbdb9bbe98a00859c42b22488f05288714437e21c412f6e8290438d6166b0f358532c3d9615cb0f558206c14f620a50bf49ad4416621f490fdeb57a647b208630af18274c7541c5e98b3882cac28d617517ee499f4333d314010538859c42f1a1c9104488554437e21c410e8485ac4554a14f11f918504c38260a1305e68218c38c6166305798552c27e65ce4cb74c59c43f1a09830ac1be3a58ed214db0e6d82b6c3db61f4b0a6582b2c2b960b2b0b5582fac2ad60a1b0f3d85eac177609cb70b485634101a160d0b218270c3d8626911f91822b4876e17e90df885545c021f8e98400829c43b16178b04258218c2cc61d6304898764c15e60a630f0985634101a1e0d0a78ae2a48d721dab0bd582a043e960acb0f1485aac17d61ccb0434afb045cedc7698a00829c43f1a09830ac1a39a43b560bab0bd5821ac3e9614cb05658572c165616ab05f58286c3cf61ccb0fddb85a42b1a080d0b06878357b5216430a788270c3d86250f1348853f43b9a08ad0f9685fa5dd5215515f60871043d3215130e10850a4c175e1698a0082bcc3de608630b3187e8c2f2643cd04349ba9c3e924ea0c734c200414e2167140348563415e616f30f798218c38c616630fd18504c3e2615130bc9b91a429e21d090df8828c439228c690fa585d2c383643cd043482b2415021c210b9890c3b18d30b2b0b5585d44414a1591196c791a6100214010b3885fc5715246b90df882a2415020a510e10b91042c2208910504871042fa2174b16a08829300d314010538859c42f1a080d0f06af6a429e217f15c5486fc4122617130b588294410c61d630f44b91043f4615f30f25825ac2ad60891395487d2c29961f4d059585aac119609293753871037b5308010a0085e343f1a141305098218c2cc61d930a258298c27e672a90fa6856b412521dcd0434822b43e5a0ac9054087085dd521c410ba58232c3e9614cb05f5853ac143617e94808855443d31eea98b1882244284217e91a6985f2b6d530a711f8082b2c39960adb1f2f82cac2e5608ab0fa58532c2b961dab0add859ec38d6147b0e9dab2a512529e290af984fcc10c61663048982bcc1426c4a8d654c29c43b16084b04318758c12260af30f09ba2a58953158d04068bd45715316710bf8a7f0437e1e8a98538859c43dea09f50f86853c43a121bf12f6e9397b41530a710b388a63410e214710b3085d2c11961ccb04e587d2c29960acb0ae5851ac3c76087b0a758286c1136155b0a5d879ec2f560bbb0f6da404564628d290ec58212c10c61d6305798784d5a52158d04fa8fbb4c78a14f0d694c29c5b2521670c694c29c42ce289294f14857cc27e608630b3182bcc1426158d6c94c20343c1adc310a78991243d3189298fc68260c2b0616f50f7a8590c3c461ec30a6e8588c117a172d1040678a613061583731487b0c1386e2290b218218c2c1a3994f314c5e343f1a09830f11850f42c8608bd0a2e87d743b9a15ad134887d34101a3fbd1eac85633c453178d0fc68260c138614dd0b21822f42c1a1edd041e9f6d47da58c298bc68260c2b0670f714c6821c428e217610b3085d2c11961ccb144f87d2c29960acb05a885dac17d6171b052d878ec1136155b0a5d82eed0c6217e90b9eb18243f9264dd0f6e850f4107a342105e685f543c061ec30b7a85ad41386080d0ac682bcc10c615f30ec58fb4cdc4e1f4ce9e4c59bc16aa4add1e8098ee3879357451aefbb723fb9314010e4885424c25a1750f6e4c5c143ffe17390f22825142a8a14790f739a374170a252138648579c11ce177b05b38504c142608630b318764c14c613f331ee85d9c2e3a14753ac2607262e0a69450b1b87ee43bcd9ec98b829a37438b21636e764c7ed452e18ec98481bb7c56d93e7f14e6485ce54d91e6c9c164850db4d9317050fffb2b244a421ee7516482ee4286ec8110e0772b263ffea2c97964c50dc2e0a1fff052abf323c59314375164c5c143ffe82c98fdc87b9bf9935c0b0e0782ee43dcd9cc98b8287e342b060a5944a485b343d9a0b9d0bce8217439860ac30e53853343dde17396ba4add2416aa1fb55da48769414aa80c9041b9702c281e0bb90b7360326280209e1044e8a30c3c76153b0fa582b2c2e96169b1be06dd2706921704eba4c5c144a4216e70fdc82ee4106ec8110a076ed262e0aab4941a4ae5242dcdab49d1a482e851422086f15c885b942e963b21146168d262e0add4941a4f9024106e1fb90b73775262e0a1fb57aa4822742dce144946f87d526518636d90bf2755263c761d3b0fa58572c2e961dab045595973729317050f70871d42a8a15e51b6c822f3129314010fc6ade24158a16c50f628213c125e16af0e17b89242b0a252105b38504c14261e1304318598c3ac6168b09f98212c2e0a08756d248f5ecf091da498a418720d909214fd243e8296c161e1f4b04d88256c1569e249f224a11242ddab449044e87b5c15720b677624ccbe45e4a15f70587829554541b4498b82b902550921ed6f224c715416aa860905b361127d0921ed7720482d9c3dc2e048f424c5c1550931fb905b37212629061c83231487ef42bee1e3105ea7812628ca1de50fda8726c1536169b0fa58532c159615bb0b2d854ec580280b0dbc4f882428ca) (ReplayFast.packedGroup 6 0x1fd542bcbe7e42f1a140d04528763415e61ef304318598c14e609730af9872cc58de1d650ae285d54aa51f9f98400829c413061d750fba8e01cc6a20af30b798218c38c61fa305d98f3fcf23a44c4c0fcf7be4386e2ac504f377be75df28ec9603c8539b5df31cd715628259b1df30af3043187e8c2be66745132179be62f1a09830fffae1e534f2c2f90b4e826742b3a171f044f85bbd647215a30eda82955197275d10fd770be62e0aff790b5187a8c134615a3407c9a3752a7263633e9d82fbc5c229d7925148762c2f1608630b31822cc15e61e73707c989f5e87209b91ccc873dc3b1e6e5f12dd783e6281a08a50baa9619301f31fff41ec7fde63ffeb7790b4f827bcc6761fff0b9c8ab143b6af2c8dbbcc5c143f1a158371bc82e742f3a085d0a4f853343dde7d3b1562876d42a8a0a4505dcadd24a7920b551ad978de75af2953931b19a37417de9d7976bc8e6633af315b5665c7b5e71972e408d6bcc240dcaf20abd0ef78ab143b6ada79051b795e77cf28579465ca90230af3178d04c185af43d7a09bd0e26859342bde0a550eda850343b1a0af30f798218c2cc6097312b38d6437cf30a710e54be9e42bde1db5289885a2c131608630b318504c3de60a550ec69a2a41719fa79c764876d5b4f30a557b88669e614e2178d04c187ffc3aea0b750fba85fbc383e161f0e77a01e43b6a15a304c685bcc3de61c630b3182ecc558a0bd7055c99cf46b3e1efd1319870b43c5a0a55048a6e1e614e209830fff87f55ef721d7505ba87fbc383e1e1f403c8568dff72c079956282f5b00f368dd0e8f7fee612068cb905d787954176a158d31a8968f415e5f7b98bc68260c3ffec33966dc85a74133a1d9d0b8f8227c16eeb239156287f5c3b320ab969dca32e43f5dd3b98b8287fb413720a8f1313b76e43ea6396733a2776e6385226270a348ab0c2ea5cdb98b8287ffd2b72169f65ec958132b73b1b90ad1876142f0a68dd4a9c98d8c153eb43964dc8ab142c6dc9b9a4be859bc16aa7a62d8dcc5e34130608756d5c82af42d7a149f0e268593411ee953915628240c386e1d99055ca32e438de1e5505da944c42d1608630fd199d1475cddab98b82b2f65039268dd0e7b98d8c39521d99054f85ce42a8a1c450522826e4177257050ec787fe43852d4b9665cc59bd19730b55256e87b84b4c5d4b98bc68260c28ca1e556688bde659e7267450ab287e8c28c60a630ab18976410c61c630b318758c39f21d930fa98294c2f1617f30bd4879a42c8616c9130773ce610020a71131b8a7fc39f214f90a78aace410c61d9305d482b2415021d910b988ea2356730a7104c18514c2ea60bd30ec588a243cd24edd048c70ce62f1a1fff409cb48e4157a149f0e26859342d3e95390ad18ab15ca721c36ca9cda3742b3de539848182ae42e0a154504dc82ee5e872098f05078295438de0bb50ff68d81c556667451c1d852142d0a5af6c09cc5c142f1a09830fff85a743d3a159d0b8f8227d647215a3731c87ee43fade6398b8285515e8721faf052a82ed43fda360733a28200414e27ef71b039d7db647368dd0e4f748e62e0a1fff65ec95814d1ba6363054fa90e42d461d850bc2bd0e42cde497d1ccc7d0e616aab390da1cc2e845d321ee124e4859bb4873170540e4872a42e7215450e228291413720bb92b828763c10eaf3d905d08a6343dc2147169e485d2c11961ccb720487955ef321f4b0a6582b2d6e32146b0ab585eac177691990538859c543321bf10bf88724429e23eed1d5c72f662b468ec8c5ecc2ee4381df3d98fff855659bb215a30ec285e15fbb283d9a8ee8267bfbb368dd31b182a7c7332497d61d0859bb9bb317050fffa3b2503921ca90a5cae364153e1d9f04cf85514388a0a4504dc8763c94529e210a3294575ef3292d960ecadc652332bb98e0ecc29c4ce8a1fa30a318218c38c6091305798224d393216710e8487834100a1bf10ac6828c4392216f53caa8542518d21c6b0fa58532c383614db0add824edaab192d98ed582eac2f56086b0fa58532c159615cb059585aac17d61e3b043d855ac1436155b046d879ec39960adb0fddba3647cbdb8d98fffb0f24d1ba1f1ef46cc29c42e0a1fff0aa28291428f20a9f0ecf8267c3b1e9e212de282d55ef32da596aacadc652332a1990ac687bd413ea14f10402b6d643b163b8d0431857b43b266c00edacc7e34130615830b868590c3c460b0d0f61853744bbe0b7d0ee6820f42e7a16ed05b6875b42ada6c010f4c85ad43b26159105988b9e3aab3178d0fc68260c2b0667450532855943f46146305318558c10c61c630b318758c15e61ff30e398552c2f1617f30ac695aa43dea1f4d0b2182f343c461dcd0f61820f429ba25df0b9e87ef416da4e4d0f4c858542b221794ed2cc500414e2178d0fc6820343e1a160d0f06853c429f2985933a287e8c14c6156304318598c3ac609130a2585e2c2fe6bec1395487d342ea215ad0e288773438821f5d05e482c95dd51985984c18560d6e32e0590f618270c87c6164313ff94403c0b31f8d0a1e89a443b9a1f5d0b9e85bb4115a6c010bf482e4c55a6bec0fbccc504c142608630b318764c14c613f333a2adc64c7b9bb998b3887e342b06a6990ba58232c399609cb0fa58532c159615cb0b55851ac14b6156b0a758286c3cf615eb05dd87b6d43321bf1051887244bdba20a50a8487b0c3d6216f50a1e85634101a269105518ff143b9a17350f9685cb417a9919985798bd64aab9a1998ac1874242d620a510f448ef04101a1ec304e190f8c787251012aae857b42b1a09f5185a69a6614e2cc9928808a5ec2bda15f30ef984fcc2fe63b8d04318718c2cc61d630489858cc15e6089305098558dc1321d094e4cc53c413ea14f9684c7326614e21d9305c985e4c10c61c630b3187e8c28261f130ec58544c12661ef3704c8742487c614f10f7a873e5a133158d0406ae2a3c13308010a00829c42ce21bf10bf8853c43c1a7cb30ac682a04cc160a413a326dc6614e216710a4285a143b321cf7461485bb54152)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6530dfd2c26d4176a1db50e7385ebc508a0aef0af0acf436f4bf3a50b8287ee43acde7a585e78568c176adba55b1287f3b774b0ba1160876e96382a31210431a3c94e461cba585ca820642f29f3a5c2d2826d5498ac3a515628ff0d3a49c3a5844eaf695fb4b2ac50fd36f6978b4a09030ad1876d4176af5a546d2fa6847f85f5a584f08ab14b45226c504f3825559661c5a59562a74930b4bd0a54252b46942d4615a30542826143b0a1785313e82274fc89d1a5c0e4820042f1ae6a50524859242f2e1e010e8082534292e22115b1282a5cbda232c341a2a44143d2de6a58bc68260d554a1e9d04ce856743b3a93c55b12875bb554b8aa50e0aaa913154bb6250ad78227416aa09e13fa29ae242f1a17555082879bcc46216630eb98262c59861f4d0b9c85c15822215fd0f5c87c3b494b3a11186a99c13094b95390ad1b7d142cc60a130f7987634171ab0a55b1287dbb614b24070538742962f1a09830a32ad8955e4a174d0fc1a54e43ede09030ad1b8fe35e4ba7251562adc931e4b713d0430b9d136e4b9d250ad187e9d6c8a1f66d392c5e3413060b4d0f4e826742b3a1d9d591c8568d278ae1250eb77cc963f460a630ab18218c2cc61d63057985a2c2f1617f31637ba4933a4b68dd0ef37b496d712415128c491e231a4b1fff047c9e31410c66e890b798718c12a615d30e8588f9415b2147d04ae7a496867a1c82d492c5a2c53ce098ac492d88c42cc6098b6892c520ceafa1c82f092c5c142f1a098305a687a74133a1d9d591c87ebc1206d6250febbd89638b2b625afe89d0c3ac4b17050e5482ae43fda0a590eaa82b9c72ae30cf7812a2895544b32fb14c69009b144b17050fc68291413720bb905478203db84a67456edcb9094431ddc258fc687e8c28c608630e318794c3ea62ca7131387addc84b0b770e6e85a445b4633cf041e9c923b04b1e53044585a2c594e2b0ae412c73742d2238d2f812c5c143f1a0b990ecc87adc16ee6f450e6e85a44679e083d1f91822b4148a17e8e7e2c25551f8b4e893414ad9836f8b30cf197d75f162e0a154505228becd778a71ed197d8b643778b3d0114798536c3db61f4b0ae585aac28d61c9b04e598ba3278b17050e0a85ce43c8a09450aa2829542e0adec50fd782ed5338a0b85251e82b9c28260a130fdc8218c2cc61fd70ec9822cc14c6b4c4cce2c5c15138a1fd70fdc82b9b138b17050e5482b9c3fda0bb972628203c17322ca717fb968f43ca5dec58573829c42e0a09b905dc87ee4151e080f0feba8b15c98a0b9916538794c12a60b5304318718c3ac614130f19821ccd58a08050a78827d43a220b14d162c2e14947a14130e098218c38c61e530fa98b29c4c4e1eb77a1c82ddb698b1fed33a28c49c764de4c5f37c87adb498b2ac5057371316120684c58edabb7c3f18b0abd0fc38269c3cae16cf76f86a316140e17c70f8b85e3c155ecbd8e862c539c3f4e0b7b0b238259c13cecbd8ffa2c29556c89bf458fffaefe3be8b178d04c185af43d7a1c4d0b268d643ee8b1fff0e248715cd1ba1d56f3a2c7bcc2cc61cb32662a04143f4e2ac505f366d162e0a0ba904349fb443b3216ed0ff687f9c289214170a4b8c33cabd983459b41b7c44f0ca0af30b318218c10261e730eb9851cc2e1617550fd385ce42e0a382113c1a45142dda1fed0a4b85c1428920b550f7085184eb727ed10ff36451614e21fff0a41821a42f520afd0afe8766428c217dd0a06822942c6a33610a2a6d917020afa45047d8551d3e0a17e74322cab1410cdfa458fffaa9143b0e0aa74f82b8b23548be24505f0875ed3e0a16fb0b8287ee42ef5e2458b82b621439521c5959fca7115b88b2ac50af367117588aec4596c28791b588b8c45156285b9b188be8494a227d11639720b67197c857db288b16710ac1af61411ea14f50e7a8521c2f5e32c31781a3b259c22df113c328598c3ce61d730b9c85d543cbe1ce7228e857842cea0b5505cf8257c2cbe14df056f87b7c13be15df0eef85f7c287e0a3f0f1f874fc117e0abf04df85efc2f1a09830a068b30c3abe1f4d05bfb044414fe0afd1b508557b7b0bee850ffd8713c65862f0347648da0d9c227865044e85bcc2cc61c630f39875cc176617550b9c85e34130615670af082d54733e1611166187d3582220afd30948590c39061ef50e2e820b42e29ee85e7428ab142ecdce85db42b2f65e20a1706db42dc6f47706173976428da0d9c2278650b798598c38c61e730eb98712c2eaa17050bc68260c3d721db9166187d358222ab11057e857f42c861cf9057b7b21610020a710bf087f8428220a010bc68260c281a1d8d05798218c28e61d8b205476217ae0aef055f82b82153e0a0ad104e385f1c3a4e08a74b82782162af61ffb05038521c3d0e9504df82c7e1c134e9f05fb88a3b23de0b1f47041b85f5c146e0ad70f6ba5c13ae0be40904eb65c172a0abd0538de85ce5b60afd057b888519bb60b17057e828da0dee220bb90579a768411ae08630afea8a841106c1110a3e964a3fa0b7d3d0ba36f4162e0acbd90f1387ed414b28d04e682c27f4eb458d058b828591c28921ee14482654162e0a0afb055c82964fa7a17070fdaba4143dc20b7af482c2ded520b17050a24a241665f2cac0f882c5c1438b2089d4882c278416aaa1058fda98224ce118105853885195ec0a17710fb885e1dc8120afb156282debec0b0a7104c1befe5dff29ff9055c87fb5a40a1e7904bc87b1c159e170504b3826e41772090f271385bdba40b08010bc68260dfff216bd0ade87a9c389a164d1e318aacc2d161e8b04c58562c10c61c630b318258c3f461de30b498574c3de60ab333a282e3429ca08e504fa877141502083105908bd9c10d2168505cc8cfebfff3507d0a93a3be4700d9ff9f3fca3fe3dff30b170ecb8255ceb798ff98fff85a7c154e14cf0e0f9bef3cff380794a9c9a3742b9ee408fdfcf2fe50391bbf9858b8533cd1ba15cef5fcda374135dabf9b19d87b9b97f3090371fc85d1d67f32ac50b2374fe6c25229590ec678fe703f2) (ReplayFast.packedGroup 6 0x17050fc6829659daa16ed35c4aa494390614830a7ea7f54124e0875105285aac3e961f1b04ad8536c156a3d010eb687e93606b1705052cb3b55dcaa16ed47e290545dfaaa9253e5e85d9b3fab140d69fc7bf562e0a4f4568708519d3b420bb910a78235b2fab14010fc6b40559daa1c490aa487524169217490e7d8551c168e1717044b8765c172e1d81576aa0f543aaafdd4c1eada40c2fcdfdd58ac1859a439d60aeb0fa582b2c12561dab0e8d856ec3e56153b1600872f4297a613d0e6e82374102e1ec30f11850f439461c170acc8ba8c29a226410f2882ce43a12091712d887fe4108a20f32518858cb5dabb6450b4b73b5628021f8d7faa85d14158a16c50f628781c2f8e08270f8b8213c3c5e092f05c0a2b556c8a082ec56ac560c382a1d55486a877943936169b0fa582b2c3b56095b0add87cac2a762c010e5e852f4c27a08dd0f6e87b0c287a14a31751853444c8215910f5a870bc281a1d8d05798218c3d661473040a8215321ab17cf799282d9c558a4f450f6b7fd562ce2b7550ef884fc43af6e0e567aac7554773e30cf1d3d6dd562ce2d3550568827c42be21d470fe382c9dd88a915555aaad9142c4dab55c5aa93d14384d8b55d7ca8791be6ab1fb93c0e6cd57020a1626e9aaf5554138e1d170fc78753d7aaafd55e23282b5b7aab15670b828cbe5524a6b890f7b8f5ec429e09b90a87755562ce21583572a855d411ea1cf5057a8749c2b2e162f0aa1bb9542fae9e550a32a8195a2abe0650e73645563f460a630ab18218c2cc61d63057985a2d89299e55c88a85ebbdcab1ca974326b9570d2ab255752aa9954179ee6550e54bc053ccabe4950b6b699562e0a9a556d2a8285c17721fa6ed2ae7f9512299a558e54a6053d4ab0997051782ebd3fca810504b76c9562e0a82550e54bc055302a1db90bfb6095614e209835acab81543aea0b750fba8265c17ae3807057985bcc3de6673d04318718c2cc6147305d98d67c29ce178d482a898cc385a1e2d57ca8245412dd9055c30a85e33c0ab08017fca822053fca8814ffcac5c15ef2a8f9557ca82ee427edaf9584aa8f314e2618f9585aa9e073ef2b08010b8285e34382ab645196197b44149216490f24878043a02094d41a287a5c3f6a3f090b798718c12a60b5518759f5a45c3e2c0104a293024397a219f0ff39021c28ba16110a746d6561002178d0fa282314298a1cc505e3828bc3c9a9fe50fe782d547e120af30b79827cc10c61c630eb1851cc2e161d8b05d9854cd3d2ac6950a1767a5613061fff58328503456421d832fe485e542fba161965d2821138d2b9c950b8261a561002178d0aacae855c22aa4950fa285314178e16d7724a82f3d3fca1fcf1f8485bcc38c60bb305aab52543acd9c958fda8c3ac5c3e09450aa2852f491d21cbcea4acc33c8b1194958fea9db1bc92b9fe53507692573fcab894e24ac5e2c2fe63d7b74926e257862a1465404aa20556c8a15d70fb385c1428926b891ebda24943cde1675656060256100217050bc6829242c921e4904a3878043a02094d054b8cb0cbda283450f4b87ed47e1216f30e318254c16aa7d6918758b87c58021cbd26048251428ba1fe7204388f93862b08010bc6a24541492164904a3878043a02094d05f382a5c292e32c32f6887fb5068a17a90f4b852142d0a0b990ecc87e9c10ea30cf388762457102ab6450ad78575d222bf32527a27845614e2178d04c182dd43eea0997051782f5c700e673d057987bcc10c616630a39857cc6b3e1c7d0fa6a185638da086d05ca6e85614e2178d04c1872a5e02a98150eba85dd43eea09971c0382bcc2de61ef304318718c2cc609730af982ecc13169fe504b7a0414175ec4150fa6a441459861ceee20ac5e3438fa1c83041685f34122998158400ade94110297e5440aed914144df01585e3828bdd0c9d015840087c0417c2157b047d87fec140e14874af2a7f962e0a1d550aa29009b9fcb145d0e6e8dd2c3df5b7e585d0a8f93afcb39c30f2965f963ffe0ad104e38749c114e0aa704d3ad893b7cb0983047982bcc2d160b8d1b908720be7cb1cb91bbc6cf963d16543104c564f962ba64e3110a768f962e0a09830fffb5794157a08430a2185e1c108e15a70a4f85a7c38b2c464eaf2c29a50bc995e58400829c42e021f716e72617962e0a1fff4fb2b83954dcab1e50ae38533c2d9e1c594d726c797fdca157b0ea387f1c164e14a77c328589bfdcb16e1557292544968ab2e5044f87ffc3f0e1e570f0f87a7c11de8a11552269b9614f21ffb0e8b87e3c3a9e1f4f423266b962dc2b2e55572c76d43ace1f670573b431365cb92e504f0a939325cb080105389254539ca17010fb885a1db9cbb6450e836739613c2b4e4f672c7ffc38ae1c1f0b8fbe9142eddb4e58fff99d442dcee8650f73693962ff6151705c782d3c149ecbf90a2766396176a1db505e782ebc120e144f0fd78525d97b215aef072c2f8429f608070b038721c130ef865058367d962e0a1c156c32bf594176a83650e2ca8d950ecabb650bbd857842a0d87658f2385784384dbb658fc68560d16ca0b9d04378c34c2dcd8b658b388560d86ca08f50a7a873d57f49a365f8088579b86cba4a546d260d97a6224028feb2c5c143ffeb56505f0855ec290e1e870ec387e1dec49b5658fffa659438ae14cf0f978707c2e3e1fff0f73a2195a62199658b828716504cad66524a8b19942aea1c8705938265c2fde1e1f1c03a929415e61ef305d78218c2cc61fa30af9872cc58de4788eb32c201c2b8e154f0b67ad8938ccb49514d328261c294e089f62326699714ca14fb04f0a21942a0d8a65e9328751c3caec464e932c278584cac46544328709b84cb88650537609962d3a15870e5387e5c2e9e1d2f0ff7a91942e961f4b0f1d8a30c12aa88650437691964b1a16e6e232f6195d0c984658b27be197898ab644dc32c73747ec5d8658b8287ee42acde865dbd285c143f721ce6c432dae2458deed24d832c260c2c860afd1ba0781962ceac064d032ea9142addc06584aa8f944384a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd4d71da8541c7a0214db0fa582cac950a177ae6a6e9935f29a9e8d5aa6c2e84c909d54d8fa582b2c17361fdb0f1d8766d1c99f94d8e13a7a341742176714c68c33c2e961ccb0fa582b2c17361fdb0f1d8766d1c9a08b705ccaf9364bde166305098294c2aa6178b3aa4639363f1a1cdd6412822f42a4a096d054e699367a0268290a6d87b6c5f661f4b0ae582cac139645694f4687b843c8db24d9e62ab135789ae3b50e13a9bd42eceb7c514c66f1362a0ecf5505d0859548fa1ac4dfa2685dec3dc2af94fa26de0749d121ee170466513614e209830fffa7a342cf21e7904bc8571c2a2e0b170bc785d3c299e16cf5fa28240d831a978d0e0aad8953fca8fc50e6b8513c157216550b828a84c17321d3704b38512598e9978d8b8285e34149e173950c68513ca28ead8d044ea44143c9e140d0ec682bcc3de608630b31829cc12e615f304c585d5459861f4d6088857f4b061ad8d8e6b8259c2e0a178d0a248cbe5197216f70e9b82e6411926ac5177d858cc12665c6304318598c38fa15f30bc995df43e9a0a6d0bd4686363caa8104e0c6c715416aa1d550a27a0414149d9e8d8fc68560c3ffefc8d0b6687b34173a179d0e5387e5c3e3e7d3b4d46871543aaab64505b766a362e0ab28d05b7add256c8ad5491ae76ca362e0ad28d9ae7a4a363c761d3b0fa58572c1156b474fe46c50042ce21fff4f8682104288215d10ee8855ec3a8e16a70ed3a0235811a09035046b48d5a11a16550e138f40429b61f4b0b558791c2cea20a4e846cf314ed8ae08db8988791b411bff450b1370236d1ba17a6c046c715416aa1d5559aa8709b3e1b0801053887ffdb21a17010bf08204411f60a070ec387e1ccf7a09034d86871543aaa95e4cd86eac35fe8a1d06d586c5c156c4a9fe547e282bec2dda0ab905bd85124619ed8750f7d82e64177209b90afd84fec119208f910a787da5aa1b28310f4565436173216551c7f8a7bd0a1b27e7104b8f085d249d90d8fffb00343d3e1c57052b822bd401a09037c0685195881ae40d0e129b5159c1a143717979c8a43fca1675201473836157217050fff87b9c28921675197c87f942bca1c0f0b7687c95e41a09ef64f082915941b16917c3087343e41b0983689285a2c10c61cd30539825cc2be61c8b0ec585d5560ca1d830e7c851f4281a2cc35cda828d43cb27262f206c7ffdfe8a176ee206c71542aaaece4fc06c7ffc28de17050fffa403415721fed0f73826e5afc2b0e10f47640362e0a1fff7364680363ffeabf8e006c7e354deaf74577fab3fd42b9aebf8f7fac7e34139a6362e7fac5ce5edea68dd4b7a858ddc3ea166f05aaa3f1429de4a29206897b447e120af30b79827cc10c61c630eb18514c3b1609530ae9854cc3bce17050a248c33c2cea32f90f07826e43b1eb9f53adc8e67c46361cbd0bdb8584428ba0b991cc06e7d6100216ed1e8092b742f6e0b993de29295411921e41600885ea3c3eb17050a32b902429de1d554ff28779c289230cf6c3a85edcb34a7bc4fb7ac5c1416ae08797d9a65bd7dcaab625251469bd61002178d0481b83d438920a490b248792412921f170f2b829342e72d2f58b82be3d4292e16554d2aa5f5417ce1fa70a2482ee413728cf50eaa9503b19eb170505dc826e4142e540f0e0ab31d43fce0b9946927e3d616aa8fc5054b82954bda29a554bea82f9c2dda3d010bd492b74dfa1e0f5cf9aa03d50c8afb34c07ac50043f1ace75056285b143d8a16af7a2285c15baea1c2f05b38512410ea78497dbab8ed42f9dfb758b38b81242bca16ed0e4d85a6c3e960acb0ed58256c3e5614d17624820bc72221bf10e4485a242969dd75f73a8595414aa17cf0417859c42e0a0b670a24859d42bca1c9b0b4d87d2c15961dab0f958734429a23911197c85a4437e215f70f9b8294411f216770fdc826e42b321ed705879278d50e9ee75e76a85bb52169ce758b82ae9d50ceaff450477bb9542caa15af044ebcd530cebdc455b127e9d7336a1482dd3ac5c157d6a1c1551daaced5726a9fe50b2a85bb413ae0ab904a2b31d4116e17674a3a8c33c65f21df76db0aa1d43b5dcc758e6eb61d43c7a7448da3ac5d2c3b56307aca3ac5c142ece30cf32c4b61d4116ea87514a9761d62d22f0751af18734350eb0b990464bb98580e9f0758fc687375776a08bd0a92825b47e45c0758bc682e64119208f92a718520c2d161e8b04318718c39a60a7304b9857cc2ba61e590baa8b30c89521f4cdddac5a4439a20b2b0b9587d2c2996159b0bcdb2093676b0a370537a4ed61572e3b58b2aa4453476b8fc536a2828dc15721c25104fab6d42cea15e6d6dac5c147ca215e50b7687c942bce32f90b07a26d43bde140d351cae6d6429e15fd4cdac5a2c10c60a7304b98fbeb136b1fd56d308769439ba16910e6882cac3e96159b0a0abd8d37d6bff350a32bfd1411de15d7055c87d9c2e0a14491867859d5016a140d43088cbe427ee82b50b768f5ec61d675b91ccf872f5492a65ed0af99251c2c22145d0431ad243056b0801053885c142f1a8b3504dc87c3c429e15fd0b4587a2c10c61c630539825cc2be615d30baa8b30c146a1e350fa6874843e6216c90e3e82a0466ae14f0c85adae25524a14834fea8720b016ba9050f377fcd74e6a15af3cd28575b3e6b1c5505aa875556c8aaed50ad7823bc105eee552de28575b4e6b1c155b2287955ae09fb358a0087e342a921d4905a48555d07a9cb35844eb8123166b1fa305318558c10c616630eb185a2c2f1617f376887f4d6174216554432774d62caab7e4ce9ac5955da6bb7e55c9a6b4d6280216710fff85e043f021df109f88561c170e1447649a85bebf26b0ab96e706e4d77c6a1587284285ded126ac935986794b13126b16fb055ca45559daa4a85059587d2c29b63d0127a28541b7c6b1f8d0ac1b48d4173a179d0e53ae8d42dcdf6358a0085d2c3b564f690e2085cac292214cb0bcd85253746b17050f2285514117a1e3b0e9d87d2c2b9608ab1a1b748d62e7214010b38ac0d42ba21dd105e8856043c8e) (ReplayFast.packedGroup 6 0x156747e27ca77a53ac67147e274a762ce215831942a3f143af21779056b827843fca31bb170f8726c1536099b0fa58532c2b96174b0a6d87dac2fd616eb5c32b0b33713b8fc50ab3850042e0a16750a2487b85d63a3d0138988c6ec5c3e399f0e4d853442c2216910a4887d2c2b220b370ba582e64388232f90e2887bdc38ee154504dc852f4397a150f0f6e85174b28deb1d8a008536c3db61f4b0ae582cac393609cb0e6885344706e15e4c18ef3415e6e1fd1d85aab24754a3a8d1d0fb3adbb42b46ff44c68eedbb42b461ee14f46a119414aa164ed28eedbb42b4609b50edab131555ca164f156287b850169c91ddb768568c1312158512908784c3ac6084b470e826d43b6ac4c555728593c3cde1ee1197cb0e831c3bb6ed0ad1a18750c22c811476487d9c65f213f6c30eedbb42b46ea1d0fb3afc450f11ea1ddb768568c558a15d75f88a3b23643b16710ac1adbb42b461575047a873d415ea16c30a4382a1c3a4e17270acb82e5c2a9e162f04978207c283e091f0a8f8550d77da1e850ac28948439ce14130e098284c3c2608630e318598c3ac61e0b0b458512c2ae61e7309f98212c2eaaa7ed0a32bafb42ade8ec96262aac450c22d110d3f6edbb42b4617af05dab582377db17050e738296567d9ebeddb768240c2cea1c2504aabd7b367dbb6ed04818568d13da14650b3abb7b438aa09555032a13142addededdb768240d33da1c257af6f17b43e96174b0a6d8b6447a02c064e2f6edbb412060b9b052d82cec926199eddb768568c2adec9ede262bfd1313dbb6ed04818568c2f5e0bb55f76bb95438aa1e554a16855bb7ddbb6ed0ad1a4ed42fadeeeddb768240c2b461c1504aab33336ddb96ed3ba28711b2ddb1fff4376aafe34ddb7bdd0546a91b30ddb170554368519564da15cf0ecf82c7c3a3e159f05d38727c153e1eaf0ee7826bc2f4e0b5705238755c3bce15451ccc85c1439520a590a24b43b42b121d890ac282e144a42d82d0a098284c151a08630b3182a4c3b2608b3053184fcd48d9d0ed8b8287e342e721c450522826e4177257050ec7bedb4173217b743b68755472ae230f4ab6b31d45b46176163b6c22b43f91876df37c853bbf6db0a7104c1925f52fc28a6d0b318294c2aa609330e7987bcc2f16448505f7821d5cada14f10a7ca25b4108a36a90a02825a42c86956d0a77897cdf859956d8eaaaa893cadb0983040282114d58a1cf90bdb8590d94da090d132b859542b19896d84c1853e4108a36a90a02873dc12d2164304e1a59b416d27bc512f9927b4174214ef0b08875546cee8d610e68659b63f1a17b76536853bc3aaa16910e6e8e55c679e17e9045697e3394db1c155c3c629b614c617935df06c9b62e0a3f77346e85614170a69c5151d8d0ed03923e5504f38759c3f4e14e712908504c142608630b31a1f84e191a46d840085e34ce8a73dd14bd98f7428d26cc90e346a1b62e0a56031e35a14b42b9e1d9f0e8f8567c174e1c9f054f87abc3b9e09af0bd3859bc148e1d570ef3859d410021705052c8512416aa1ee15216a3f14619e32f90a778783dc95ae9ad0f4285614170a25210a098284c10c616630ec98794c16e60a630bdaa75e42f6ed9ad0b7691d141192380b0bd4826e43c421d8f0540870a42c8222f8ecd6cab15ea5a1636f4d6c5c15ef9aee550a5c826e43b1ee6ad25b49d6e461d62e1f0e5e852f42f6e145d05cc8917c39ee34411ab282eec3e960acb0e658c6abcd5b16ed1e808536c39b60adb0f6d92b743e9614cb05658572c2f6e1dcb059585aac2ed61c9b052d82aac2f5609cb05cc823e4119214d16d50873dc911e1c51052888294ffc617b0f256c5c15ce5af7cd6006852e4150a09850bc28b8447a761d8b0fc585bb47a02086304b18536c15b64add0f298594c3e960acb0bdb826e4165617ab04648763c6fdedaa10b0889ee3ce5b17050f4285614170a25210a098218c3b261e531ccc826e43b1ef52d0b768f40429b60adb256e87d2c159617b7059585eac119237ef0bd485844385222f8fa96dd6e4733e30eb0bdb85844397a08c91507614b62e0a17a3346e826242b121d890ac282e145a1ee42d7096829d43cea1766f096c5c1463ae7aa51f2a8259c14e217050b8e8dbac7caa1e470b2382d9c29ce0a5905aa853c4d28a15b938648c3ac28261e670e5e8218c3b261e53168d82e8461763f55144f8299c38ce1c2904649fb43f85bf7b90bdb6f0b62caa663cee16c53ec2c0e084705838755577998c2d8a7d8751c3e2ee86505f3650b6382addccf216cd77c3b9da42dd416a60b4945276010b8e95a73b05b763d0538660b71f8a7aa50b376a0b6ae8a17a6e416c5e343f1a168b0f458218c38c614730af98254d9fca08bd0f6e825b47882efcd9d7f8fc8b5f9bff45051373f374b9a0a96c7e6e3f14bbd9f7cdcf64b11942c6dd7cd8fff8501c3b8e171704278233dfaaa1ccedde6c50043f021587696682c1b579b16550483a2f371f8a533cf9e6c213c105e1d556ee664f37801a0ba17ee6828dcc90ad010fee6c72a5ba6af010eee6c20042f1a81cd0e40829242c9214fb0ea387c5c2b2e173952e6e3f14292ea6f505d0ad89417ce1fed04348764c2f261f9304318598c12c61d8b0f798562c2caae924c0e6c20042f1a9acd0ba287d14118a16070fe3858bdcd9abba547e285954179de6cd8b9ca3f14179e165528c4875942ddad554cd66f4b343c0e092f7966a6d342f9df2cdca2687b8416cdd2cd8b9cb3333259b16550e13ad893459bb62504eb70b362e0a09450aa2876e429a21cd11c5785244b411cccd8b388560d2e9a08f50e7a82bd4150e17270aa1b0334384aa0cd746687b8439cde8cde8aa8f40429b61f4b05cd8296c1676089517328739b419b16750e73703362e0a17af6ba685f5c39ce14495aa6bdd342d6e0b997c9a7dd362d2221ef222475d362caaee54cba6e4d35169aeb4d6da6ad894384edd354f4676d3613ae9b4dfe9aa7a33d69bcb4d0fa3a3f13969b09e14f4662d362df6ed352b62827855a69934d8e54ac9342dda)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8d0ac1a37f4139a1dbd05de85ef42bce7f0564d0adbb5c9faa6ed0537859d43dc20b556efe876d4151a088d0ef7b934415961f2b0a688564587fa1c150e129b514102a15e50f9285e5387fbb6ed04818568df18a08eeeefec5c156dda15a3640882ee42c1d8dfd8b82adbb42b46f6fd53768f5ed5dfab1fd5cfeb20449e09b9fd844685c156dda15a305dc826e42c2e831d048b6c7f62e0ab6ed0ad1b93f5337a9efd0446826e46aa6831d0b8767bf76dda15a33e5e6bbf7c9fa0867477ef46f42ecdf6fddb768240c2b46e4fd25a2aabf428ce08675b1287d9d55ca89495b88a344355fb1705797e87ee42fcdf2fdf27ea4bf428caf4dcc97eef3f56dda15a34c728ab15c41215d6de7eedbb5c9fa1c15667e82ed54599ccfddb768568d29fa09d70b2ab4f8329fbb625727ec50043f1a1fff0ba282b142d8a1ec50ae68281c3c0e17c7041387c5c2f1e084f0f17824bc165e172f045782abc2d5e09810566b3df5dcfa0b66e7bec5c1414b2b6ed04818568d76fa17cf05dabcf34382a1e555b226edf756faeb7d05b366df6382aff44f5bec59d596f9ab7dfa22adbb396fb17055b768568c16aa14490f70bf2342bca1db50e4d82a6c2d361c2f0fa58532c1596e049659a876ac3ed617eb0f9585bb43dae14d1197c8bc942bee1fc9052282c3d62fa2da348be82e643e6db17ddb76aa314105d917d8b388b68c72221f370df88232411f20a516d50859dbdcfb17050e4287a142b0a0b8535ee8504c38260a130f098218c38c616630eb18764c2d1617d30aa584fcc109632f90afb9e1256dda15a364088f5ec111a2f25418e82c3bb8fb0a710b828260d6dda15a34cde823c42cf209790abc87b1c2a2e0b8f05a782b3c2e72bdbd04c482e1412ce1675052c82d543dc232f90b7b8ab1439aefdbd0edaa1ef47a0214db256e826e43e961d37048782cac2bfa1cd12bbe858442cc6155324f661ef62f1ab6ed0ad18e67ceb7216110e9b8232493da1e530aa98218c2cc615f30ee995df48952308afedeff3743c9dbdbd8b82adbb56b7a09b50eda8259c3c9e0a59416e6d6f62e0ab6ed0ad18259c14b2c5bd8f70a51330b7bb6ed0ad1827852899d9bd85cc874db337b178d60deb46f4169a16870f938e085e9b9d1bd8fd382dec2c8e3821646e706f62cea38210bc6abaf4169a16870f93bd3735d7b08010538adbb5427a09890ac487624390a1e850ac282e15d27ae0bd0b8087c042fc21fe10408850442f0e0a010a8087b8416aa30cf197ca2f342bf62ac5057dae2f47a024add0f7d8232493da1e5304a98218c38c615f30a7182e4c28c238e4dc5ecc3ad292a75b90a5e85c1c3df61edd0a06927b410aa2f810f29782f610020a710bc6b9cf41492094904a38780429e21413197c8218c142e15e304e9820c439b1e73d8400829c42e0af4dd0a4085b443da209d10f5387b8416aa8fc518678cbe4144e1cc7619e87ee42e8dc33d8e54af4f539ba1e26de9eedbb43b6ac53d18758867ceb721cbd0b088231c28ba8edd1cc0b5f947af5c53d8b82adbb42b4616ed4008826e42d8de93d85388260c3aea0b750bba87dd4132e0a2f0b0fa6173427b0a7104c1ab8f43aea088704cb828bc2c3eaa5cd71ef58f4100208810a4087a9d65b9d63d8400adbb42b46ec3d0e54ac8f591ba1c810b2b87b8416aafc8d47e2876d539ba1e96d91ec20056dda15a30f8085e1c3dc20b557e46a3f143b6a9cdd0b837b0f7987aac3d956282beb987bc8dd4616871551f99b43d8b82adbb4120615a347ee8241c3b5e98e56c088755472ae230f0a248c33d2ada16ed052282ee46aa6ffdd045bb83841742be4cffeec7e356dda09030e6eb61d45b46460163b663f7616aa38215b2ea3f143a0d97dd8400829c42e0a1fff05688274416e21d7b0aa38271c2f8e1d27045382a9c134e160104b8a1b742e8e0a595b76b1b754dbae4090a138289c3fda16556aee8591bebbb25171c7fa1433abbb17055b768240c2b461d550a248c33d2adab1dd05d08a6352a1a174b0e65b5534118db1dddb768240c2b46d87517928cbe4118e16c70e638232411f2214f2e31851f567c98edddb768568da24a08c90f458cf95e7c9a6dd8a32acb738dbb9add5b7661b762e0ab6ed0e2caab7535bb0bb5596e8509b55bbb6ed0ad1a69556c4a8cdcd96ec591c2ceab6ed766e876d43c4e82dd9562bf37739ba09552642b5f1339bb1ee154827b3776dda15a367e2abf3319bb0a5505137d3762f1a09835b768568d91ba1d4d0f4e826742b3a1d9d0e2187d3d278acfc50eb7723761002178d5b2e87d14298a1f8f0517852bc12020b017b2eae5743aceb6ed04818568c2ceac75d0e0a82555039a4c850edab5f14285dc75d8fe785ce42e0ab6ed0ad182d54289230cf197c827dc14aa647b772a85bb47a0216d70a6d82b6c3db64add0fa582b2c2b96173704dc82cac2f5609cb05cc8743ce3d21461389e876d58742142edcaec5614170a2d8f0eb38504c16aa086347e28c33c65f208e30ec9876cc3f9e0a550a30916242dda089d1e8085b5c95ba3f790e347d9763dc21d66db2ec29c41306bb9d0eba82dd42eea1f750ea78587d30baaa5ccd2ec2adc17325d00d52ec539c2ceacfc504b785ce43dc217055b768240c2b46cc5d05aa85124b73a32f969aa876d5f739cc5d8b828227417ae094505dc826e4291eb6ed0ad1bee743b6a25bb0afe99cf330bb178d5b768568c131215850a73859d416aa1ee1197ca3f142fee096f052abee743b6a168d057985bcc3de608630e318598c12e615f305d98262c5986c4150fa67ee7787421ceeddcec5e341306b6ed0ad1aea742d7a1ebd0ade87b3c389a164d67e287dbd8b3a1d890f42856144a4209e70a098218c65f215e304e98f814141e16d9056c82b241061c59d8b9c82d556ddade9d052abb95413ce167548ce876d42bde1ee1197c99f1b233b0a715b768568c78c6168b04c58218cbba1de9ddb768568c2dda089d1e8087c0c386e1e8b0e318574c13ce32f905079919495ba1db6dd4eff474384a09555c4ebca742cea) (ReplayFast.packedGroup 6 0xa590b82adbb5c9fa81630e5487fb4ce8a14490eaa8c33c2caa956d0a72a5f0c284a1db705cc8c49b02c7e4fd5b12870db7cc70a7104c1a118c3aea0b7504438721c2a4e0b270ecb8753c3fde1e1f656182ebc29ce17390b82829642e0ab6ed0ad1b93f580f21ca97231ab50c131a096f057987bcc3aaa08630b3185124619e1fa30af985e4c1316956d33a2a5f0d34b9e463db768568c170abc2cc231eee8dc0c615670af38791c2dce0b7b0b238219d5dfad30356a18e0852a85e063d3d187fec138e1dc70b8b8233c139e17390b82adbb42b46fbc3129082965cc12e4fd646e8713b4f47aba30fc38269da606be42ddd1c59c43be214470bbdaae8e2e72fbc304c4856243b121c850f4282e157b4608fb0e7d8551da605bda3d6d1b9a8c15a2157b69816b68e14e2e4fd05f0875ec2b0e50850a788784c3ac6084b775187c1dfd461d55186792a145dde0b2b0f9585bec3e960acb271e8536c2d361ee11e80b3b23fd47b6ed04818568d6d920b06f751edbb42b46861151888fa642a0e0b555f88ab4d3cd470801053885c15c9fad223698185f843fc208110a0887a1c14021501656182964120eca236c91af28c15f6b6257e916f28fc9fa1ca9579182e84531a174b04658732c3e9614cb0565821ec143615eb05dd8b005fa4615835b768568dc9fa1d554ab6b3b0c3df615694e91857ec74de1ec30f118ba2c649614691a25850a4fd45af23db768240c2b46e4fd7e91870543aaa928d4ff28c33d579a140d0452bc88d905afa750a39871cc390608630e31874cc11e60af3189082e2c703e1424fe91c741c3caae42346916748f6dda15a36892b543493d98d23db768568de44614730e398218c38c6144b0b39877cc1716cb10ec91c5c142f1ab6ed0ad18ab1415f60bb904dc857ec27f63f4f10a785a2c3d1608630e3185f8c17a615f30ef18574c296208314d11b188c2f521d390b648c63b8c47178d5b7685aa41252558904ec6688e2f1a33d527ae851a39447b6ed0ff6ab0f3e447140d045285e53a4470801053885c142da21ed104e88229d95860a590a1387ee56dda17470ff6a508c3aaa30cf60116508f10460a26f211edbb42b4609730ab98218c38c6168b0a25877cc1716ab110a416208e2e0ab6ed0ad182ee413721cc7400885b1b804717055b768568dc9fa956d4be18231c177209b90e6385b1c119293e579f265f0f6dda0903727eb61d59d86298cfde1c200414e217050bc687ffd6dda09030ad1b93f52fbaf2c305f087f842822157b047d87fec290e1e870ec387e1c1402157165618241d5a861d07052cad8953e1a1d55057d82e843fda950d0f7d873742d229ac30ecc827ec679eabcd0f6e820f4287adbe514978218c619e14730af98d29ddf9a1f94e761edbb41206e4fd0ba58732c3e960acb05cd87f6c3c761d9b05dd8b0051c999ac3db768568c2caaf5dce561f93f428ca99bcf961c7ffda286fcc30e7d85c5c172e0a575f218219bf98717050fffa130c170e1ccf050fb930c28de1e455b768568d8b7a4028f261c51956dda15a37c066130e2b06b21d546182b0c2b0ebe430b736a30f3e8691837061b430d618799430e277430f7c861e47577e7830e2ce2e4fd0ef88541de286b6ed0ad1a150b3e8716710b82adbb42b46e4fd59a1aad0c38b2c7430ef8b150c2a0dc743f27eb6d0c3b8eba9d0e2776d0fc9fabe430f23a3bf35687e4fd04eb85bec15aed942d9a1eb50d46860ad758a18575b468716710b82adbb4120615a30e2cbd50c3be2dc2cd6a1edbb42b461c1550c67d50fca86be437ca1a550f25061f66f2a1c5955af99a543a5a2a16f38a87eeed42a1ffd14160df943db768568d36f9d9438fa3a66f332871705727e8771c119e0a595dce7c50ea10aeeecd8a1ce0852505d1438ac187ffc118614c30a2387a7c2bcebe438a0087e35f88615490ea482d24168e14570aab85c156dda8a430e4b82ed5b4861c592c7185f9bb48783d50e54adbb42b4621994f866290e2e0ab6ed0ad18519414b21ee16c86b45c415726aa2fe21c560df906df830fa1a010c382a7f055b768240c2b46e4fd6221829bc176a93cce221c59d412aa1c250b82adbb42b46e4fd0a2487b84da8a32f96c86857942c1e1db50e5ca26d43bdd8043db768568d93da08eeefc1c7e342b06b6ed0ad1b0e0c173a179d3442b9e0d93da0b6ef3c1edbb4382ad383043782ed5e70608370eaaadbb4120615a3727ea74d3e707b6ed0ad1a4ed3a70709550b82b93f43dc2d28ce1c1c5c155306e5830f22bb60c558a8582f6c1edbb4120615a3727e82ed5431a15d76e9ab6433cb07b6ed0e54adf850b07b6ed0ad1ba60d31caa7350ad77a60fc9fadc7cd4c1f93f4382ab1830a32b71f363071705052ca860b2307b6ed0ad1a7a0b4307b6ed0ad1a2a0c39520ab97741a7a0e176ae3b4f741d5e242e0ab6ed04818568dc9fa942d04da876d5687a14491cab88c3c619e956d05cc822dc148a0bb97fee62a0fc9fa928304eba4b35dca99283db768240c2b460bb50eaaa50b3f90714010b3885c156dda09030ad1b93f42ba21dd10e538769dc1061f470e2cb620c384e0bb56e9aa5133b107b6ed0ad1b93f428ca1675044e85784734aaf956262a5133c107b6ed0e5482ae42e0ab6ed04818568dc9fa0a590a24b9c0c384e0bb5539aa0235269a1626f381edbb42b46e4fd0f7082d542cea944d1052876d42d5681090fa5abe5429b63d00e981c50042ce21705727e82624390a1e850ac282e144a4214130e098284c2c261e1304318718c2cc609630eb182a4c3b2608b30b4585f4c38e6154b053184fcc2b66084b7901821042ba21dd10e538769c3d020af10f23829645b0aa6ed0e1387b8416aa1675105285aac3d5609ab397187d2c29960acb0a6d856ec3c561f2b0a9d8b00473667704f901c5c143f1a15835b76b93f520061ecd05ce85e7410ba14cd0b739a21560061ca95376821bc2cea1ee105aaba00c3b6a1eef0aa282914177208bd4946a7bc3d00717055b768568d90220bb90a076c00e2e0a1fb9041b6400e2e0a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd853db76b93f539260bb56b498569c13cec1bd0e377414f6ddae4fd4e4982ed5ad260ad10b23b06f4284ddf93db76b93f539260bb56b4985a74130e14a7042b87d3c113edc7d0fd771e4f6dda9c9305daace4c2b0e15075b768240d392609b505aaa4dc36727b6ed4e4982ed5ad26dd930ffd85c5c3a9e09cf58617764f6ddae4fd4e4982ed5ad26a5930abd823ec3d0e1f876e3e8241b4b27d69374c982d1c3b2e14570aabb4c0df525e993eb49b464d43261e1f0af3b4c0df885d193eb4982c9da606e692d0c9f5a4dfd26d30347497fa4f6ddae4fd4e4982ed5ad261fef6e3e82ebb1d27d6937e2185b9df525d6938fffac874143de6938fff82c9c2d4efc830f237ea4f6dda9c9305daaf90d5df9ea938fffadbb5c9fa9c9305da8712429f61d470e8b8565c3f2e1c570f2b87e9d837a1496ce49c20042f1a1fff45898720438920a490b248792412921f7b0a7d8251c3a8e15170e8b8265c2b2e17970fcb8715c2cae1e570526b2b0c292e17390b82adbb5fb4a0be70ff685955d6261fa7052cadbb4120615a3727ea1c4cbda29b4505d0b4bd30e27b6ed0ad1b93f4152e1d5567e67ac4e170a252110f285ea3162708010b8285e343ffeb6ed727ea584c3e8a08c50e038581c178e1fc7044b82e3c3f1e0a2f0b17854bc3a5e1f2f0a57872bc12020b01656182f3d622616d70e2c85955cf4a2d8f11028c4836227b6ed055c87fb42caab6ed0ad18759411661cb305598218c2cc609630a098762c3de6158b1290ba4932c270a710b828260c3ffeb6ed0ad1b078c11e20a790b3c879e42af217fb040387b1c2b8e0b170aa782d3c2e9e14cf056785b3c3ae2178370f1851955df21ca9055c87fb412ce1449052ca178c170a165561f1bbf8cce8a1fa30ab18218c3ac6168b0bf98520c3906c0130e3e82ee42dedc0138b8285e356dda1f4d04fe826e4121defe38400adbb42b462c674df1a9f8c28d2329718938a49b4fc7b6ed0ad18214c55661d630b598b28b37c7178d5b768568c51060ab30b598258c3ac6158b04298c5ec3905c3e3f27e8293c3aaa30cf4ab6a5f0c3a6e73dd0b3185b8c2aa60b0b52f185c443f423ffad2f1c5e343ffe42c4c2f1edbb42b46e4fd56a1a5135831a0a4f05d08a634619e3cfb197db3b0db379e1e3f27eb71f4289dc1e38fffadbb5e5c6169f0ec382e1c154e1ccf0e0f8287c2e3e1ee77d7185614157214377261a950c28ddfae3fde1894846e0a17050fffadbb42b46c81145ec7cb8e2e0a178d04c1adbb4120615a3727eac8756ec6154d0b4e87a74133a159d0ece8710c2d0e09870f938529c10ae1f4f044f85134170693c56561875bc3f5e0ae7052cad8943aaa14491cab87f5c619ef025055c87fb52ada97c30f5ba3d8c10c614131290a9c931ec7b6ed0ad1b60936ec7178d04c1af98c157a08430bc38211c3d4e15a704ab87b3c293e1c4d0b26b2b0c38de09e70b82adbb42b4617391e318aacc2d161e8b0ac58218c38c609630fd18504c16660ab31290ab50c3ede) (ReplayFast.packedGroup 3 0x171f0f8f900a428de09ef5ca98ec142e0a1fff5b768568d39261ca9055cbe54c390a1e8505c289484111a14130e098284c3c26d7e104318718c2cc61d6304dc8764c2d1617d30aa584fcc10961e8f79b88f5ed9a09f953a074b254b72a71fff5b768568d3926c4c50bb77254e2e0a1fff5b768240c2b46e4fd4e49826d43b6ad69304a28291417721c0f7b2987b84da8aca0d64f07d94e3ffeb6ed04818568dc9fa9c9305daacf84381dfa53efc9a294d94a61d7b0b038211d8f25ca53fe29b494b14a709c70fc787b3d8f25d253ce29a314c11f61547044b8255d4b25fc53855e8269c395eb392ce29c7a1c114e1d2f0a4fa964b18a7b6ed727ea724c176ad6936829b614d67261fc70eb3b06f4179d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb6ed4e4982ed5ad2688d3053c8201c2b8e0b170ba78533c2d9ee1e2c469c5c143ffeb6ed4e4982ed43b6aea937d2985a7c3d3e1d8705c382a9c2d4e0a570e6787cbc383e) (ReplayFast.packedGroup 0 0x3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 23, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scStep1C 1 (by decide))⟩⟩, ⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scStep1C 2 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩, ⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩, ⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 0 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 2 (by decide)), ⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 16 2 (by decide)), (sz.scIncC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨⟨(sz.scPropC 20 4 (by decide)), (sz.scCapC 20 (by decide))⟩, ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b12 : f 12 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b92 : f 92 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 24, 65, 79, 84, 97, 145, 185, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 24 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 185 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h185 : (2 ^ 185 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h24, h65, h79, h84, h97, h145, h185, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 185/2=92 by decide, show 185%2=1 by decide] at ek; simp [b92] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b42 b48 b72 b92 b103 b106
