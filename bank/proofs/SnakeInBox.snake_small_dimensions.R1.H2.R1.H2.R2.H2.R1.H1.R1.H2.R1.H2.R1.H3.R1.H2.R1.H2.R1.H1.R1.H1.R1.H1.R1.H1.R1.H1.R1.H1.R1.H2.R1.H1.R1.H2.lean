import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 20342374506501))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 21442020368391) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933))) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96217938911367))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 26939175854093) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 88520954929289) (.fork (leaf 101715094462601) (leaf 101715094446217))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))) (.fork (leaf 57727112241189) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (leaf 130303739125901) (.fork (leaf 130304812884133) (leaf 130303739076749)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 25841409253391))) (.fork (leaf 61026049810471) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508503) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 135802505322675) (.fork (leaf 105015642742935) (leaf 135802505322647)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 51132458688525) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109789777520525452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61028197523471))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 117112149942421) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 70925010329693))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619))) (.fork (leaf 16309379299) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192107185) (.fork (leaf 132507057856721) (leaf 132507057660081))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4210951)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424097))))) (.fork (.fork (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14362001427) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14362001467)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 13422362691))) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 14227824724) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c916f087fc42de209f10af885b7c170217ef0f7d827ec148e1e5704d48a6442d121e3f0b8f87d9416a6151d0fed820ec399616cb051d851ec2af61ebd0b5e82ccc187a0bf305b948ea6180214fb052b82e0413e215c905c385e1c3f0e09fb0efd85fec2b4e0a970b338315c53221e3f04a2882a4168a146f14e48f14439bd20a98ad98578c13c614a30631881845a2209f29994c8b2439f60847052b89b242f0e1f870efd85fec2cce0c5714c8878fc5b923a298e6f8a8a63ec2098d0f2d8556c3ab61ccb04e58772c12f61e3b0b3d87af42d7a09b30a728ff442d86173311e4c2fcc7b931c8b05b94b7262b7a154d0ea687c344b2129c98fb0826342ab609cb0f15856442e6126c985e4827242b920a891fe048b26180215870a3382e5c13921ff1054485a84131215891610855342e3e16df14c88737c3c7e1f6105a9826342a3a1e5b0e6587f6a62930c0105e485f9c102e0a170e7d827ec2ff61587052382fec139215c90b78827c4509309a9054482e02409317450f3c4fe263b9209b30fff820f45be216bd051d854ec399617cb0b95826ac29b61fdb04dd825ec2f36172d0f0e8587439d2148b0b84822a416e60963042a85c94392a15050f1a4c22613661fff044c8237474623c310f5e858ec2d960bdb0f5d829b46a131df30f51494262a9a1d4d04f18578c148609030b7e4b82618021497054b873ec13f614fb042382e1c14ce2bf09a04c300414ae1e570aab873ec13f617fb0ac38519c3df61e4715f8c7534170238611b384f7c639f6149696f8c20f440e23e810b5e4e7c629b6172c94f8c300413661e4b04a58552c16e61e3f04bd855ec399616cb0f2d8776c1076397105cb8315c39f617fb0a7d87e1c66e215a104c68f24439bd337184e4857243fe21fb10f0e87cf42cd939718f5985acc14260a53053687cf42c3936718b60857224ce30c0105c38299c139216a10aa64f1c6292e0a970e7d827ec2fce0a570fcb8f28240e3083d05964fec629f61efb05fd873ec13f617fb05cb8795c142e3ca096d8c53ec3df60bfb0e7d827ec2ff60b970f2b8285c6da136b18ee4826cc3cb6155b0e658272c1356097b0f1d8dcc43d7a16bd1858c737429ba3f318454824f416e537318ee482c642e3208a89598c26cc29b6097b05968b4c62c7a0b729a98c7a2413512531860082f24292e0a970e7d827ec29f6084705c389942746308dd0ac887af4486215cc9e18c23743d7a09cd1218cb9042c7538318e65825ea506315b305c587e2c15393fd18a7285b0c3d1a1f330ead8772c2cf533d1848c82cf247a315bd0521852325ba30a6d0f5e8974617b616cb0b1d4a74639aa0bb498e8c256c43a316cb05ed4fb4639961e5a9768c272c3c7536d18ade8ae442b653ad1860082f2414ae1e570aab873ec13f617fb0ac387bec3c8e26509068c300417920b97062b873ec2ff614fb042387e1c4ca13d51860082f242fce0817050b873ec13f617fb0ac38291c17f6265184e48572417021e891bd04894639f60a569e28c5bd43a992c518bfd856244d0124518a8c87274126a30518bb687c2a40a314d50a9e854625f2315bd0f5985acc13263c2095c8c7acc2d6609d30ee9827cc152616fc92c8c2bd42df9399184e5878aa532315bd0ad987acc2d66169304c989a46598209f29d48c56cc2d261d0b0ef648a46594215b29e48c5b8417c20b809a48c73ec108e38609c48c56f43d6616b304c9887027e231eed0af68242c2fb9271185c9877b43bba170b04d487d5417692d118ee4856cc16c6084b0fb782ed4148a0ad10e8a87cb429b61cdb0e6585b2c1456099b0ad5874c429ca09910f1a859541151201184238311c39f616fb0a338219c2a9a0b0d154048f86129a1f1d0f764b78618020bc904e4857243d1216f104f88fb8613520b810523827ec3df53ae1860082f242b7a173d0ac38761c170e17870e7d85bec13f61dfb0a7d8201c15ce15e7054b8599c170209e304f885bd4395a094d058685bf43c0615030ef6827042ed217dc9330c295c58421cfb0f44889862b0e09c89e30c318c610236410fb74918611aa0bb49c30c2f2429320a9904d4481862be617a313d0851ba6f431cf104d449e863b9209b3044c879142b221dcd0bad87d6c399616cb04d5825ec2c56163b05b9874c43c96163d0e688e304157922a18b7a8253279433dc10ad94b286292e0a970e7d827ec14ae1f971050c7acc2d662f218b498c8826e4315b30bf38205c39f609fb0a4b82e5c3cae0ae30f5985acc2d2635c09890c56cc292e0a970e7d827ec2fce0a570fcb8fb02644309d304f9488863ba61d429e10c774c2df92c2185e48295c2aae1cfb0bfd8561c3c8e34c09fe0c5bc413512fc185e48525c152e1cfb04fd8211c170e34c09ee0c5acc4b8235c185c5827ca4b8315bd0f5985acc152621c1862185bf27d831eb315608db063c1609f29360c2bd43fa616fc9560c56f43d6616b30f018b3063da616fc9a60c26a42de215c89c60c5b74115128c184d987f6c12f6161d17a0c30f416e537418ff8826242b12171f0b6f82d4c107a151d0b5e8950662821fda9ca0c5b2c17b6166c98a0c732c147521418ed185bf27c83099104544b9062d961f5a9b20c2b44148a0b310f968ba04145522418e65828aa788317310fad8d1062d96162a9220c73ec2b0d38418e6585d6a508309d104544c1062b7a15b30ad182e8c5c0137818f6e87af24f031dc905e487fc42d121d8904d485b7c2b521e1d051e822a2530315d104d44c6063d42166490c0c5a2413513e81851d8ba06399614da9b40c77ec2ccd26818fc38272275030af104d44aa062b7a16fd0481875343c9a179d0e46492062fa616b29c40c215418720a849840c56f42b661d6305b185bf4134609f29d80c2c543cb209f89980c758c2df923018622898027a0315bd0be18570c2df925018ade856cc2bc609e30ed185e8c5c0316fd0ab1827ca4c030855061c87c12540317fb050b4c806150208a90f658b00613961daa9a00c56cc16961f4b04f94a00617023001850b85fec17f5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f0d85e48271c2b8e1cfb0efd8211c2f0e386104d487a241391250d8600856f429b208d90b7e85ce417012e0d8515824ac39961dcb04bd824ec46aa1ebc9e06c30042fc21ee105c049036179215b30b9e87854122a0aa90f5482664176927f5842e8831277eb08010b9882cc418821fc105404b7d6145614ab1a2a497d615021fc104984a7d6100209bd0472825144cea2e750e658532c6eea0aab0b558272c3b961e2b0e7582cc42e620a790b3c8208414822bb49bbac20043b9209bd05a4875247daa16e90f15822a4139608710a75829e417320a2105404b9d6145614ab1f6a499d6100209bd04d5876ac399609cb0515852ac3ed61ecb059885cc416921d49053c859e412421d4115dac2e64150133b58400826f43ffe17b50fda851d438ea1537059b82fdc3fee0c2f05cf8277c3bbe0bdf0fef830fc147e0b010fde829f45f2a0c4f0f8c8a55466693f358f2d8756c39961dcb04d585aac6ea93335909a85af414761e3b049d8732c13961dcb04d58a0d2426b323504d58732c14762635951a87af2746b1e590be24a8d63c7a2324991ac90d439960a2b0a55828ec41a924358b95825ec406928358555824ac7da920358ee488d543d7a163b0f1d85b2c13961f5b0555878f4107a08a914ea876a42b9929d584a482d2416ca1c889f6ac239416921d4904a28e15275ab399105554ab563cb6155b0ead8732c13961dcb04d5878ac3c7616ab106ac7af46eaa17d517a24dd563b920b490ea485ea466ab16e9045448d563b9209b30f1e858f44aab08a90f6e82dca52ab09b30f258252c106a0a3505b98995612f6177b0e6585f2c145614ab05d58d15616921d491c2ac7724166217310e74876a411512f958600826cc113223150b258792c1296154b05b9878fc12f6157b0bf28732c2d961e5b0eed820ec131a1cdf0b7082f841046165d05c08831429f61efb05fd82b7c39f609fb0bfd82e5c3cae0a171cb88db442dbd23159aa288454722a26c49a8ac2f0c138616fc9c8ac30047a020be114004845618022be51b6282e0429f61efb0e7d827ec292e1e571a008d99479f230150bce8ef92602b1cdf04c68dac415be2a650ece8ef96107a16de95f2c259413ca16b50f5a854d43e6a14c90e6485fbc18020bc91b6282514170214fb057d87bec39f616fb04fd8251c292e174705238795c79f21e3d0fee8c59413561ccb0515828ec166217310f5e82d4429221f5d0a8c823a4135131658ee482f2411523c25153c4d99654ca2665984482b7a74cb1efb05c04a996180236c505c0853ec15f61efb05fd873ec2df609fb0bfd8561c292e0b970ba38291c3cae0a171c308d00453221e3f04a2853947d4a3cf898d2c53443d2208a89f52c772417921fdd1e9287fc45e4a1ccb04d587f6c4f02171f144285b7c3d1209a90ad48fc963c7a08a89792c772414560a3b059887af4664b09e91192c58f470093d2585e485b242de215f104d485fbc29d23c2504d58732c14560b3105a8854643eaa0ad10fb74f0963b9208a90b8a88f143d7a093b0a9d8772c2f96092b0bcd82cc43c6a0b510fca85462478b09b317a287b741456092b0e658772c12f60b9b05b98bb163d161e349b62c2f844d8b1cdf04c682514658b1e5b0aad8f316399609cb04d5893163c561e3b1462c7af4618b2f450b5e4831617f62a011da24bd163b920b311a2285cc2768b14fb0f7d873ec13f60b970f2b8a6426a8b1dc90b708737c131a09450f2d8556c399609cb04d5878ac3c760b310b9887af42d7a344584f4821a4115138459bf48de14608b081718a48fe1613f60a471c304de1679b22e79044c830c45a0a30850ee482f246af2158705c3873ec13f60a57054b8f3e43c7a083d0b1e85b7c3d1209a90ad4822a4580a09aa9242c73ec172e16b29442c2d4c2a39308586008211c148e1cfb04fd8561c3df62b058ae4827c417012305851e830f470092d0584e48561c170e1cfb04fd85c1c108e0b47052b82a5c79f21e3d041e858f42dbe3bf91602c732c14761ebd1c02c7724136616dd056e8ffe611520b7305d585f2c2ef53bf98ee482f24136615b30fff826ac29b609bb04bd822a416e615a90af9826a413e6205105a885f443e5a090504b14f3e62b661fff0b5e828ec399614db04dd82cb42e5a0c63056887dbc12c61545044582b8c13e614a310304d5e613922de10ff885b7c107a16bd12a0878725cf325b90f1f8226464f23a28953cc56a41351327984d98b2e4108a154505a287dbc28de0ad10ac8874c41456162b0e6585b2c29b6097b0fad87cb42b9a1e631adcc2b7416e525b9935c827244d920a8904238b08439f60b9714c849ae62b0e1f870e7d85fec14ae0c5714c84b2e62b7a15b31ba0827242b0e0b870bc3873ec13f61dfb0b738295c2b4e0a970b338d0e415c60c6316f88b4442dbe09f30b86857cc129a2b31057a8732c2dfa0a3b062185af43fba1e9c9a1cc56f42b6614a31030827cc111623d90fee820f42dbe170d0f4e89b04129923d98b5e828ec73b21ccb0e688e7c273b31dc904d9828ec2c761ccb0b65826ac12f61f5b045482dcc3dba09cc9e6cc30042b7a15b30b9e8746415321e990a5a826d470c2084706238291c2c8e1e470e7d85bec13f61dfb0bfd8741c2b0e1cc704e387f1c28ce1ce704f382c5c292e0b970f738545c3df608e70be38555c53221e3f1e0c82e0454521cdf0e56825446e821ec90af88d8647a320ae30a518818413e617dd04458ca6412061e0304a685bb42e1a0bac994cc56f43ffe16fd0bec8218c3e1a08050bbc8241429721d430fe985b7c5be2083d04b185af4628209ba9e8cc56f418c62df10b6f85c34129a0af5047685bf41886169c9b0cc30042b7a20490f5085ce44433259104a64f06613e21ec91d1489066395a16f504a68ffa43e3a0bac9ff4c56cc2e7a3f109bf4c93a43a3209b51c308211c148e1e470e7d827ec2ff614670a4b8205c2aae15e304f18940418c6146f0f228a7245be21cdf0b6f8b724402124e9860082f241366089918a48cca447521cfb0ac382e5c1392) (ReplayFast.packedGroup 6 0x9ab0e35824ac16621d310b4882644150208a905e0878f42caa1de89fb1c78f43bd12f638b758306c6db92763840087e8412c20a8099b1c20043b9220c304d882b44798622c304c7853947586157713318c1147f4526638eda8998468012a6396318726c1396161a9e31c762452452c6391808c18c2af2149b0b6587baa60c70c39042a85a927f473ac30abb8ae8c4f4714671a488e2b2574715b31aae8a9745cba266117268561c3b0e0b870e7d85bec13f61dc704938229c2dce08270ad382a5c2ef23623051d824ec39961dcb0b758306c12561d310a488564429ee1579118087bdc3b1229231a91c27cc4a4717a30eca85812524708330baa87194176a16950e624d88e2b7a09b30f5e85af415ba1fdd0b1e82dcc12f6157b05bd8732c2d961dcb05158286c39b615eb0e9885644159a14f70abc88c043dee1d8910e18253477da1e9c90e1c56f417ea0b0d0f968a60c2df93ac385b08752475aa0b309161c232c49853cc38b258552c131e24c395218bbb46d0528c385688b074748520c385688b07474863743840082754611a157b0ebd82dec6d5a16cb04e58772c2b221691050d87b2c2bd615790540828e43e093a43931a85af2548715b30bf38205c6e421cfb04fd82e5c3cae16b30f598274c6d813f838e618e2725f0716fb0ec34de0e75fa09f293c1c2e1c13f60a9695c1cd40c136533838a6a87e241066378d0f4e859942e1a16b894c1c318c3b460ae290c1c30041792173d14414da0e10021dc90f58826c429ae253d0568855dc11ca0b61187682cc251070b8111fe826a4167a0b950eee87a743e160aa10fb188882460715bd047e8e40a5a0709d90e924d40e440635b910814e40e2b66177304d188572420709bd11018c234157a0a3b0e658536c3a7630029101c26f42af61d7b0b658272c39b6173b1801c94b4295920038ad985cf42ee60b95059e82ed43d3a08490e6a48ff6179215bd0ad985e243d3a1fe90f0c824642a7a09a105da827cc2c863afd858582b8a55fb08010ee4853443ea20a810a6587b2c399609cb0515876ac7c82173097bec59ac13961c9a93bec3004292e0a970e7d827ec29f60a67115082e024afb15bd0b598fcf43d65317d8b6587eac38d13e7d90a082b8a5cfb0c010ae48272439e2098905c04c9f6712209e2913ec5cf415ea09930f5982e5c2f2e1cfb0b7d87d9c15ce15e705d689ef62fba16ec9ddece7743bd12bbd8e6387f1c2fb208049edec56f414ae32bd0e7d87b24172e16b30f598264c15da16fd0f2182532757b0af50e4682532657b15bd052b8595c39f616fb05cb8261c2d661eb306248fcf613260bd30b7e4dcf618020b97062b873ec2ff614fb042387e1c70c23b2c929eced144d723c3d14c882e5c39f608471d1e8e1844f993a3d860082f24176217b10f644f0f618020bc90ade8295c2aae1cfb0bfd82e5c3c8e16b30f598264c2dfa1e4304a682bb42b921ec90bd88e1824bbb1d090ef44e77614d61e6b0b658772c3dd61e1b1b6ec55e43e0926dd8a4b82a5c39f609fb052b87e5c53212cdd84238791c39f617fb05cb8555c6da120dd8ade875342a9a170d05868b8242dfa09030af148d76395a218d1cf64b5762aae29909aaec56f43a9a154d057a8813262bb22410e98485762ec60ae29f2ec7d7415792e5d84238c2144cbb1cfb0ac48898254bb0c010ade8e18429320a9904238311c148e1cfb0b7d827ec2b0e1ce704f38581c3e0e1ee70f7d8239c3fa2269d05c0856242e1a09a10f648253411da0af51e2685a724d3b09f1120c87b22553b0ab90ea14ca763b2615f10f59824942f2e249d8b7d87c9a713b1f430fbe4a2762f261f0a984ec59543caa38049f8ec22543c692f1d8e7c8dc762c56271d8b6582faa763b16fb05ab87c2a663b09bd04d98248c2a460b230f37856443a620a2b0b158732c2d960c1b05f58721415aa1ef8990ec22b42e5a09830e864b07610020a3b049d8732c3b9614cb0495874c41662169105d082a0277db0c3312c84afb63b9209b3040a830543c692ded8aac87df26bdb0c5716288834273db1cad0ade875342a9a14f510264bbb628ce16670e7d877ec14ae08571b6848bb613e60b931676c27743e1534ed8ee48c8b45eda3f249476c77743e1530ed9d6a8792241db09cb05554fdb62aa208e897b6c2e44137a09b3044a85b743c6a1c690f2a851c416e616a30605827e41806149290b6c53ac39761ec3053c859e41472095905404c9b6112a1e910f7c4f1b6137a09b30a918748c1159386d8ee4826cc157a0add0b6e82dcc11521e550f3182a143bd23881051c852225b5b1cad14464d6b610021d7b1b568272c15221ecb05404fab612561dcb049d4dab61002097b0ebd8732c13960a2b0f65874c42e621f5115164e2b6180214670b33873ec3bf614fb042385e1c765b26c915824acb628ce16670e7d877ec14ae085714c8494b62cc61f7c9c96c200413561dab0e658272c14561ecb05988e8b617422a2d8b3082a02645b09bd04d982af415ba0b730f3187954150a388104c58760c15a52fcd9da289ae44f9b29cd06004ef36136615b30fee858f416e615f304f98973613a60a4a9ce6cda0410ad29cd92dc8ac12639b0c010af08738417012ecd8515878ac399609cb04d582aac6ea922cd9e4883002799b1dc904d985ba4127a1d4905b98e0c4295520cd84008772414761e3b049d8732c13961dcb0a65826ac1556092b0ea482d242dd208a90438876a44be92e4d9c308d9364d922de09326c78f471813a4d85738579c7fd1324d84bc853642df93c4d84a185bf2589b1dc91cc6826ca489b20491286825e2509b15910f2285cc2409b0b0d0b7e4fe363ffa1ea297c6c26442e61378d8fe98558c14953b8d8400826f438ea15ac91c6c26743a9a0c0104ce8ca324b1b1cf505c04e63629ba1cdd1ffc4c6362f960baa90c6c519c14ce1cfb04fd8295c152e248c9546c7534651b2dc90b7a82e02791b1ccb0a554b2363c120a809a46c27ec14cd248d8af18c10413c5288d847a87532611b09b30f258252c16e5))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8792918775c2bb20b150f81887cc15ea1f370fb08a1325b0f09b30ad9827cc111609d31f838318c16c617d7042a8251411320ad11c408306c14361ccb0b658266c2af6308d05b987c543c693f078ade856cc2e7a2a070ba2825e4409208b105718278c2a0616fd0fec8550c3f4617f905da8312c293a1ead047682532540f0945044c8e01c480e0ab9046a85e12480f0b851a054e01e2b7a154505a2874d42fae0ab90eeb8292c6be6089d0fb08750c44321f3696fdc295c657a1cfb05cb8be4253f715b30bf387f9c102e1cfb0b7d827ec2b0e0b9704c38795c13921eb30b598bc84189138fb8ad98a46c66f617e70e7d82e5c3d6616b30b498574c13e5337b8ade856cc2e7a2b2d135c89b744afa09c90ae482e5c2f2e1f97042b876243f6215f10e7d85bec13f61dfb055b820dc2d8e0927045387d9c3bce09170bab82b1c104e0aa70bd382b9c3c2e0b570ad385d9c2b8e1cc505d68b76c108a154505a285d143e8a1d35045a85f5c3bae15d90bb2879641132383b151d85194107216b90aa18a4ec39c6233b1065827ca4677173d0b4987c2c13ba1ced04a687ab25277154d0f9b82b443ec20b310fdc898ee3c563a3b84e5853aa547715bd0ad98574c17a609f30b7e8268c4075383b8ade8238c73d6203b8ade856cc2dfa16b904c9851943e0615d30e7687c2c13e52ddb8ade856cc1132249b11cd827cc2be6169312918775c3c8a0b150ac88b16c41b60979102487f642e0617a50b7685c2c176920db84de856f4136615d90bb2879644cb616fd0f7e8268c7f561f030e6582bd43a76097b0f9b87df416e617531a354996e3ac617d71b5682b44611a315d13694b16e2b7a15b305718278c16161d0b04d182ed42dda16fd0fd285e943bea178d0ea148e6e2b66173d0bb985d542ba60bb50a3285e545936229b10654ba6e12f636ad0e6585a4414562afd059848a6e16c615630b5c4b26e2b7a0b3919264926e2b7a15b30b9e8986c13e617550ae9874f4176a1465052585e542c86304105b185bf42d7214d905024a46e14ae1e570e7d827ec172e081712be4986e2b7a169305d1827743d66372105cb85e5c4d7226dd0e7d85bec2b920ae304938229c3ace0b570af887f343e161cc504fa824d42dfa39eb8b218310c28c931eb860082f243a321e99059a852d4136a1499054c886cc2c220b110b8887c4429ae09d7049b82cdc136e0bb70bdb829dc2cee1e8104c08e6aa46d715b305cb85e5c10ae1cfb0b7d877ec124e0a5705638209c2b8e0ac504f9825e4653a252304d187f6258d739030b7e4d1ae137a1edb0e9d826b43efa0c0d14604feae16361dbb0f89830924f570b731c18828ea57570c25058d85c6c399616cb04bd8566c66e539ab8ad9856e4128a312b0bf387f9c102e37210e7d85bec13f61cc70fe38519c162e0b970b138795c3d6616b30ec98264c2d2608371679827cc10c617650eeb8574c5b5a0b15051b89fcc3e6d312b8ad985cf4565a26b9136e895cc172e17970fcb873ec2df609fb0b638289c124e08a70fd387d9c2dce1de7052b85d5c158e08270bd382b9c2bce171705ab85d9c65160a3718a585dcc2ba63f4b0ec485d24175a28cb0bee8e93413da1d9304c98b3cc52161df49465c5cf44e9620cb8e9e8292a7e971ec90e32857c43989274b8ade82d8c2ac616fd0b5c8264c13ea16650ec485d24175a15ec98a5c56cc13e625230b498775c63e6173d0ac888e2c3e6e1f611426858ac2d960beb102587ab42bc5204b8ad98528c13461d0b1d80877d4106e15f10ef648e2e2e7a0b3d12c585e146815258b9b4585f4c6aba1d890fb187b2460a20a9c9b45cea2c3ac6340a9d45c56f4757a16fc9945c56cc164a1d6505628ca74106e2cf30eeb82c544fe61f3716d685644521609f30af9887cc3a620ad10beb85e142b0a390b8eb187ae2521715bd0ad985dcc5416227d0b7e8982e10c63a0b8ab182b8a5417355d04e98902c15c60b631a05c830c2fad240b8ade8218c3ec6090304c988dcc14960b1d04a649fce2b661f611cf9827cc6be617d705b185e126be70c39042a8a3ca73e715f310f98a13263e70ba31676487ce13660a2b04958732c3b96097b05cd8c23416e60a550f1a4b3ce2b7a08050b028540c2fb128f3858a879643f723f738fb5853ac399609cb04bd8766c66e7308d0f1a48dce2b7a173d0ad18240c4f7925738ade87acc2d662f9112be8a64414261d9304c9828dc14ae16571ede8caf4106e16fd0eb2873ec2df61f370f648250c577a16270fb087ec42b0a1dd70beb82c543cb20c39061287ee45367171b0b65823aa436715bd0ad98d74c6e7a386104238291c3c8e1cfb04fd85fec292e08170aab8a6442e461f2305714fcce3ffe1dff043b82d7c39fe373d16998a0cc786638609699c30042b661db50ea585d2c13e60a570f2b8555c39f609fb0bfd8561c3df61e471d964f0ce148e1e4704fd85fec102e2d5c9419cc5245f99303385e4827242b9209890b4485bc4610a09a895e9c5f9413ca1d1e91e9c27ec102d3dd38be98d7b42d6535d38ade856cc182608cf1b9e87aca43a70b4f04ff82a7c6e7a24809369c20043b9209bd04d98532c13561c6b060d8536c3a761fbb04bd823ec7486163b0b6587eac17d61f5b05dd87dec5526379304548225438d2345305b9858f43caa1e6304c5852b4150a15830f1087df415020aa311894d14e137a16a304fc85f3418161dc50501871b4292537938400826f413661e3d0b2a8fd8c6d260b730a4a85a8c13f217cd0aa08280c1502162115c14da4e137a1e6317898262a55271dc904de826cc15ba16dd184e88d5416e608a90f318262c7ec62f138a5682a14143a26129d89c759410aa1e349989c272c10d5231384008256413f21feb040d8772c2f96146b046d871a4128217cc9b09c5b2c39552613855282e0c15a52a138f1e8595477792213840082754611a097b0abd875ec16f61ccb0b658272c3b960a2b050d87b2c2bd60b310e98856442d221579054085f043e0929e38400877241476093b0e658772c2996) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x295f8e6589b4a62bf0c010b6087b043a492e5f85688cc726cbf15b30f5985acc3d263220992fc2794747a311e9e2fce8b410012c5f85628249268bf260f0e984917e183e1e5905374a17e671e1d6e982fc2af415a22c1c9fcfc26f4136609230e9182732773f080104de87ed428ea146f0ac8857326b3f08010ee487ac42b620af70a7b85bdc3dee3063058a884dc17892a9f84f78bcdc1872169e9e4fc200417421fb9124fc20841661389f85e4856cc13e60a3305c987c2c3bba09a90f4482b242eda169c918fc519c2cce1cfb0efd853ec108e1787188fce184583d211f8a7d87bec39f609fb0ac38291c70c209c8990fc2e543e15221f94b7856ca783f0b6304f94b07e18020bc904e4857243d12158904d4873c417012fef8ad987acc2d660a9319104afbe172e34911af648fbe100209bd1f37828ac3c561ccb04e58532c3a7614eb054087df43ab23aef92b7826f255df0a2b0b158732c2d9616eb05f58d5ba49df0b1518774e3be162a15911877c87cc3a6120ef84de87ffc16c20b310f158272c29d61cbb0b3c87ee42d061ec29ab7c75e439f1256f8b3c85a0c3f71296f85c587e2c2939216f8ebd8c2327cdf08010ee485cc41662169104c8873446401226f8600874842e421f849a37c5f643c09246f840082d842cc21f4f06278753c2b1e0a8113d7c532c3d962baf8e658272c14761dab16d7c75ec6b5f308d1cd7496be39a21d309cd7c7af446aa16bc98d7c20d44caa308c9f57c20043b920a3b049d8732c3b9614cb04d5824ac150208a90e4885cc2715f0b810b8682932615f16bd04a4883b43c752f2f8b988fab42d79272f912882e5a765f1cfb0a334acbe2e620b310b488abf27a5f1ccb04bd8c2326a5f092b17668772c127616bc9897c255416e5212f8515824ac39961dcb04bd824ec611a3a429917c2004137a30cf0f2e87adc121e172f052f8277c12fe1f7f0aa7859bc16c208e50ac88a1341456162b0f158732c2d9609cb0a6585bac3a76097b05f5853ac1502308d04ac87ee42cf216830fbe82a8c2df21d790e8289b4a619f15b314bb8bfdc13e6238f1dc782f242b7a15b316e482bd42f1a1f630b7e8758c1886218305d68c93c3bba170b0e76826a4621e2c769927c7c2c13da0b9504ca85fc2689f080104de828ac2c561ccb0b65874ec3eb61f7d0a3a85732771f32f70efa4ae3e3cb2161e99c7c7964123d238f85e4856f42b66173d124785bf417b21d6306218290c6b6e094d0f568578c3a1616ed05d688ff413520a6910014923e18020bc90ade85cf411fa09a30af187c0c2bb209950f8587774135217630f5687d543ba2094d0f5085612621f0bc905f48306417692e0f8f5e8d83e5da214ea9307c890418353a0f8400826f43afa0b7d0a3b8723c297e1d6f0fb08cf5c509a0a811ffbcf71c14552ff7860082f242b7a15b30b9e85dcc2ac61f8b05c58212c2dfa32f7173b8b3dc135217dd056285bb417120bad18c087a7265ef15bd048185c0c76ad2cf7860082f242b7a173d173b826a42fba16ed0ef682eb42fe217890f4e85c3439421ead0a8c8578c296a15030f124a5de2b7a15b304c985a4c5c012e7785e48c9dc3bda1569053482ed264ef0bc90f3487da417692c7785e4856f42b6608fd0b218310c14861df504d0855343fa221830bf485864175a0bb50b85827b26b6f15bd0b9e8ea442bc61f030b7e87ab41486094c9b5bc56cc3d6616b31c4885a4c1716081704f98d2de13f61e56925bc7914148a1fae945bc5d8c616f15b30fc582e2c3d392f3784de826cc17c617e30409827bc2d3e091f0eb7821542aca0b150f5285f14426f089b0e6582c6a5c6f093b0f5e4d8de135608a8931bc772413661ecb04e5876ac3af608a905b985c5414aa32d6941bc2f242fe214a90ab4829a453a137d785e4856cc16ba175d0b764cf5e2d2209750f3085cc41682162b0b6587f2a53af1dc904d5871ac7ec608a8976bc24ac43e61dcb04a582e6c3c6932d78a6587b2c399609cb04cd875ec66e538d7860087f9c142e16fb0bfd8589c17f6295705c04ed5e2e7a15e30f8182bd43d593d578e838731c3f8e095116794e55e691a0a9694abc30042f0a14a10ec24f95e2e0e0a2705e885e124caf08010f2c8ec043bd60beb0e6585b2c299608eb054082e8460af1e390fdc4815e162a30e69fcbcc7ac4f2e16771ae949e5e2b7a15b316b38788c2e461f230edb85edc161e1caf04af82f7c3cfe16ff0a7e873f43ee6373d0f5985acc11321d930f0f8cc5c15c608450aa282d142e8a1d35045a85bbc12de0b150bb28845a662f1497054b873ec13f608470acb82e1c5c9a30330b194845e18020bc9187382a7c43a630330ac38761c39f616fb0a7d8211c2d8e0927045387d9c100e1547056382b9c398a0bad0eec8db9c170216b904f8821942d1209a91f7382b042ed21eec9f73c270429da08e89b73c57046b5a308d1c734ab9e3ed608eb0e6585b2c2a36171b1273c53142f8938e785688a78c748530e78400821546be60ba10b308d6b41502308d0a65878d47acf1ccb04cd4b59e18020bc90ade856cc50661611058885c443e2208910a6b8275c126e0b3704db82edc14ee1e8104c0872a42d5238fb051b8a7ec565a26b9136e827242b9215f1041b855945bf6299105cb85e5c3f2e08570e7d85bec13f61dfb0f4385b1c144e16e70ef38245c2eae0ac704138759c15ce1e1705ab8521c2b4e17670ae3831245b0e17730af985a4c538e2dc704a282264588e16fd0ee98d09c2a8a0b450beb82ae43bae35f30ea187d84161a1f369a13c200415c625230a518775c162a1e590ac88e7cc13f20ba10b30877ac478f0a811ee3c732c29952dc78ad985d1415c60b0b11b54a71e2b7a15b30b9e8318c768e174504bc88124116225230b21826e43fb2308104c285c0c2bc60bb50b8587f342dda1ead13a3c7c7412993b478ade85cf4128a0899162385bf418860a430eb182cf42fae0ad10a4e8e20411da0c1b04a68732c3e6e0a2b0fb082cc2588f09a31fc382d14116a15d90f85873b43e05) (ReplayFast.packedGroup 6 0x4691b40887dd2f523173d0af28764c3d6617970b7d87c9c15ce15e70e928ea4499231ded0f4a85f72a9231731059882644f1231dc928f087344537e47e0b848c86fc3ed5509185b9858f42d794091849e85af2fe230add1897822a2de230b593d8887ee43e4a14c4b388c2f944fea3c0cbd88c26f416b217c50afe859e2e62308010ee4826cc16e632d704bd85dec15021ccb0be5828ac17562bbf05985644639960a2b28f05244610021dc90538851c482230a810404822a2bc2309bd175f859e29c2309f70acf8213c57da099b0ecd82e6c399609cb0ee58532c1556092b3e08c2d2477ea1d48b608c28ac2c561ccb0b6585bac17d61d79057c56046425e284cb408c280c3bfa1678b808c24c43b5214f0b008c2b741815401184c8824c2ffc31d550faa9bf8613524fe18562877c4124957e1846882a02cfc3212f28f051f86100209bd05cc90782d7c314e504728533ae7c309bd053c87ee417fa1f58bef0c53c416915de18540875643f714de18ee4826cc102a0c150a6f8552c157a1e350a9d85f2c2f3551e18598823447cdd41e18400826f43b321fb8b770c2f2413ca15f105da85b243d2a3530bd70c5d44b5c3169105405ab8611a23eaea570c8f4c3cad72e18e7d853eaa5c317413170c5b2416420b80be70c2d8c11aa0ae305da85a5c3bf61da6b270c2d343f9944e18600856cc2e421d2111378561416c60b790eca827cafec317210e9085612dec30ae105c053d862b660847052b8e1845c9a09f305c38235413f615a705da54d862ff61556b1b0ccc0486c315b30ad182b8c16c622eca6b0c2234a181756185e4827c4a2c21e8904d4859442bba08e8a4b0c73ec2fce218ca8b0c7b242d6a0ac8a0b0c5bd413e2094d0ea682b2490c224190f8e857b43dda1ddd04295a9863f0a1d8505e882de43d121da336605f186179215bd0ec285e1412860bd10f0c87a243d397861913f87ae4d0c30b790ec252186179215bd04f882b243e3a3fe90af687bb4160617691f7355e86180226631fff83004179215bd0ad9853ec108e0a5705c08e1845c9a16f504f8894c43b0e0b8704a685bec13f60b0d05738569c2dfa3edf05b189c4413e55ea18faa826a2dd4315b30b9e8561c162e1497276087b245c9a09c905718218c11da0c470a4c85dcc2df61ee705f382cf4393954a18ade856cc28ce1c670b3388c7c39f616fb0efd85ad43d6a15350f9a85b9429f61707042382d1c2d8e1dc7051385b9c2fce1597052b85d5c100e0b570bc39c4842e1a15893a6087744a18220510b7e827cc1346389eb890c300417920b810b7a827c415921e8905e8826a4b4420b7922208294413815a218ac28e42c7cad4a2196d68519c463e1cfb0f5a85f9c46b95c218a33873ec2fce0a571a0088632c8430c0105e4856f42b66173d057a85bf43ac61d430fc287f4c11421dd104f982cf4135217a30e4e8777415c61f6d1d8e8725ae78316fb05ab54f0616e61f0b0b1e8f972fb8315bd058685e343e3a16fd390082c0c2bd945c18f5185f32f3830bc90ade8253415ea08ed0b7e85a74393a1d6304a1878643f094ec18ad98561c292e2e4d0f6482b8c188e1e47047685e8c2df617fb0f738555c9282169cb660c2b8c4f060ac8ba60c2f2428ce16670e7d877ec108e178704d485bc4159150c18a5c8758c6dbd40c185e4856cc2fce1fe7040b873ec2df609fb0e838561c398e1fc70a3387b9c148e1e570564825342de20af50476826a412a217d90e4e878142a7a4a40b4a0c750c92831fd304f95c506137a09b3046882cc414561ccb0a6d874ec12f61f7d05b9824342c7a0a630a565a90615c64a418bd1827cae48315bd04e08201c180e16fb04fd8719c184e094d0f0282c34428144418ade856cc3db216fd05868758c4efa0ae30bd1857e413e63e570a9e8de32ef030c010ad987fec2b0e09470e638519c16ce1ce704f38585c292e09970eab93c04c3020b8104f885bd43db20ac904a687c742bda1eed04858214ac30315bd057d87bec17f616fb04fd85fec2e8e0a470f2b8285ca50216f52540c7b64409a094ca940c2f242b7a15b30bec823f43b460b03113f8318c16c609f30f8587d743bba09a91eab87a243d0a15190fee852b47d020abca780c3004179215b30fff9300417020afb0f7d82fec2df609fb0bfd87c1c2c4e1f5705238795c142e720104418758c15c617a304f98222c6f1a1fdd0a9e82f44135217850b7882fe411d21f5d055e828ec399614db04dd8258c295972018ade856cc2dfa227f0ed18bdfc76ad6c0185c9827ca980309f10b7a827041592094d052887c747fd16801860089e8c608a2663106e8e7fc7fff1cfb0ac38739c13ce2e4d16f08291c153209fb0f7d8239c4d3a0b809cffc30042b7a15b30a7d8211c14ae0b811c308b9342dea25310ec3825342df60b0d0f0b85bf43db21da30f8182b8c5eff0b931e0f4ddfe2b9209c90b788d4c256ff14fb0f7d873ec13f6158705238b9324aff1591058a8abbc3a61317f84e38571c5e1a1cfb0efd82a6429f608470bc38b07a44ff15bd0a7d87bec17f61cfb04fd85fec292e1e57050b8d0047cf937bf84938229c777f1cc504324aefe2ea208a899dfc2344166123bf84d982b543e2a1da512dfc254c16e539bf8e7d8229a537f1f6b18dfc22a4437f1ccb04d54fafe7e7e0800975fcebbc65bd36bf84de826cc17c608130eb78247c50be1591058a8abbc2f8a284d058d882fe7b8e3c5e9f9fc5a441322303f119f8234415023ff71f3748cfe10021dc904d98b074725a0b310454828ac3c7a1ccb055e8532c38d614db04bd82b3415ba0a81045685cb416e616210b458fd8a607f1dc904de82e8478be0a3105658b074725a16cb04548596c39b61e3d055e82b34643929df8b98898ec2cf121df9d1d829e27dbf0ae304d18eb826dbf09a10fc28781c13f61e26996fc730c3ef922df8b51852543df12cdf847685a7269bf1d1f04c785ffc16de099f058a887cc2b22284d0e988f17c39a2263699afc20043b9209b10a7b85bdc3cb2359e9cafca17c553d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1784ac54c2f243932169904d45c2a6108e16470e7d877ec3f8e17c70bbc858129e53417104005dca63b920a790a75873ac13961dcb0ecd85aac3c6a0ba905a458ca611820804a194d2b2418017d29850c8292aba5308713694c582415014d298a5582d22ea53092704538731428c945298b228796475dd59298fb5873ac39961dcb0a65984a6135616ab23645f8a618020bc90ad985d043e6208510608877d4135217f105908814413e61d951d4882ed4180a1f550bbc5b0a610721639049c823bc3e3e17d30eaa85192b05317150b6e8764438d17029860082f242b661d930e598274c2fa609f3056282654124a0bb50f1282fc43be20bd90608826a42f460b210e9087c8412322450a6e4c7d342e5975c984d4827cc13a6153d05255e72668020bb4ace4c23043c0969c98b638229c2d721664a8e4c28ece41241c98e65874eafd93147b0f3d8732c2f9614cb04d587aac8d930b49248887522b5930aeb0be582d6a959317210b5c5cb2639121d48a964c7a543be21d24a164c20042956096b0fb582d2414f21c790f2096d228993080104bd875ec2ef61ccb04e585f2c2956096b0fb587b2c17560b490ea4829e438f21e41248896d262c8a1f58b5a4cdd542d794b498a3d98c2414f5534984d9823743d7a0a3b0f1d8732c1396097b053d85ccc3e6616530f0982dcad29309c9173e88602e293083d0f0685872c29315bd0ad985c8c3e4616e2b724c53ec3df60bfb0e7d827ec2ff614970f2b8285c4a014a49840087724137a09b339c485c043e021e110488824c41456162b0f15824ac399616cb04e58772c3a76097b05dd8556c14f6093b273887af42d7a1f7d046e82b742e860b730e4597222e713080104de95c241102148126c4996242d794d8984de9fa243d7a6589851d878ec399609cb0e9d8556c9ce21f7d0ba1906263fea1d8cbf44c26f413660add2244879d42d9a7a890ba197c22f51309bd3644876343fea1f7d0e9d8732c14567c898a96824c2b9136a090b995b2262ab64d7104e585f543c561730a244c26cca1120b8d0f2d8732c12f62d30a844c26f4136617430a6197c263efa173b04e5875ec5a6157098400826f4c0e255090fda821d4131a1e5b0aad98c26399609cb0f1d87af42d7a4d098b6e82b7491e1550984de9d024e4121ebd0b5e823742dba0add24788732c3cb61dbb0a3d939c43efa174305c68763412ea15833ab89a8262a661f650e495c826100209bd051d878ec399609cb0a658556ce2e174098ee4826f413661fff043e859f42d866ef10b5e828ec2c761e3b049d8732c2d9609cb0ee5826ac29b609bb0fad87aec2ab60a7b049582e343b1a284d326885f54148a17330f99907c4a3e20931051687344115216dd1a8482f32a3e314cd0b18822b283e309b30fff97bc629160962b778c7724d9e21ebd051d878ec12761ccb04e58772c1356155b0495876343c7a152d2008822a2d9e316dd056e923c439960a2b0f2d903c42d9a0b8cb478c732c976148f18ee4826cc1356097b1f98503c63b923325049857dc63b92173105988264413d208a8b3b8c30343b19477184d9874ec2e761ccb04e5828ec3af663718f5e85af415ba2f40aeb8c7af4460a16bca6b8dcec4136575718400826f42c1a1583054085ccc29961ccb0a3d5c5c69ce21f7d0ba1905c63b1a0b8d0b06825d415014e718f3a8530c171956718a6587b2c8ce31ccb04e5828ac14761dab14625c9c6100209bd0fda821d454517c718bf38205c39f609fb04d38291cc8e3386105da511c614ae15570e7d85fec2b0e1e471c3085b22c0e31dc904d9874ec2e761ccb04e5828ec3b561d7b23d8c7af42d7a16dd056e8fcc297630a3b1d215cec63cb6155b0ead8732c13961dcb04bd878ec2cf61ebd0b5e85ccc15ba3dc8acd8c7b94fd622a4317c887314172e1cfb04935fac63dca146515218be44a0a208a6ab58c7ffc3ed614bb0fdc829e416b21ec2a558dfd84180172b1860087d0429821deca158c56444cad7cb1860087784dec16cb186008538413c20b80aa58c5cf4624209e3245887e5c13f65230a458c5cf4946217e70e7d82d9c3d597f31840099344a3c20a2b0b15878ac399616cb04e58532c2dd61d3b04bd82fac3eb6155b0ebc8c234f2620b6f0ac885be445be095925685e4c6137a15bd04d9856cc3b4617a30b7e827cc1106088b0fbe82dcc15861e75056e85634139a082d055e5a8c62fca1eb2a518c56cc2fca3ec0a918c5d9c3d5962318f5e85af415ba2d30ae18c552c146a14cf0a6f85ffc3dfe31aea218d9344748578318400925442e62169105408532c3d961ccb04e5876ac5ce96fd18ade8295c3cae1cfb04fd8525c102e330104f15af463df64bd19a5b8d002e7a309d505ea828d487a3308d196b825ec2ef61ccb0be5852accba30bab2f68517462c562e4105e6567463d7a69d1851d878ec399609cb0a65826ac15565ed184008772416921d490e38859c4822146d18e689ab82f5a317310b4882644e6214ad18aac9c504150152d18bf38205c39f609fb05cb8795c6cbd4cd18f0185bf2e9a322cd0bf28b6c2c9a308010ee4828ec12761ccb0ee58532c1356092b0b9882cc42d2209910e688234411521dcf0acf82a02f6a308dd0f5e56d463b920a3b049d854ec39961dcb0be5826ac1256179b0b98826441152084f04728afb2f2a3469104de56546128a67e0b4a8cfabc3d79495184958d4bc3b962e36b0a8d1f8429d609cb0f1595242dca351e105158732c135614db2328c22a439a21e3d1e365a94610021dc90e9d85cec11761ccb04e585f2c14561dab05e582cc41152175105405e1463c7a1cd1055e8fab4126170518b739414639f60b96b028c22a42da2080914eb57e463ed614bb1d7787b0c2cf157918a9e82d8c4b9947918fbe87b0c3a761ccb0a5d52e462e2a14710f1a87924178a08a50a6257646395616cb0b8d53646162a0af8bac8c25543c695591840087724137a09b304ae87574165e08d105408532c39961f6b0fcd85d6c8d2209ccbb48c5a442e6156918afe852941049) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x389105cb85e5c3f2e08570e7d85bec13f61dfb04238249c114e16a70fd387d9c2dce1de70f8b8295c2d0e0ac70f9382b9c2e2e08c70ad38599ca3f26ef91e068c734459a240d14bb89404610209a93dfc85dcc1096086304818b9daf7f30c010ade856cc2e7a09f3059e85d8c3a1609a306218590c148672b105c082f64164252c90f4e87314175a0a652f3c547e62b7a154d16e488e3414861c8cb77cc56f411ea15a32dcc55be6179215bd0ad989fd4acf209e30af18dadc172e17970fcb8215c39f616fb04fd877ec108e09270b5387d9c2dce17e70f8b8295c2d0e0ac70f9382b9c2b4e166704d4894046102297704f985d8c46060b0b0e858310c2c860a431887829342a9a16f5338888b3417b2697905da911a43fd25178b4bcc2f2416aa091928bcc2b143d3a1e2505d6979e6506e09ecb73cc2ed4124a0b550562559e6624226dd1e389f1a2f4f308010ee4878442a221ef8b93cc26f412f61d7b0e658272c3ed6173b20dc829e42cf20bd70b1c8b7b2f0f316c70b7385d5c8b7148798aa9820f4137a09b305f98584c92b15fb984008772428f61e7b0e6585f2c299609ab0f55822a416921d4929dcc21c4591963b984d982dcc12f61ccb0edd851eceb731c930f99556e62cf215593cdc516e62a7a3382bcdcc2004137a1679053c825642c720a393a5c506e63d9614eb0b9d859e42ab264b8bb5cc20041802165904ac8549415020bf1255cc5704170172b98400826f42cf20a7904ac8556412721e393a5cd53643ef954b985b187612c97309bd3d6c87df2f1731cc70b9382f643a4948b98b1e8262ae1731f7d05b985cec13961d7abf9cc5b8472295f3984de828ecb6b21e3abb9cc77241476153b0e6585f2c1356179b259ccfc74115173398ee4826cc2bd2095513d5872f2ba732f830f935b4e617461f0aa69cc23743cd9753984de87df416b20a950f1a8795414aa1d38a49cc78841501713984de826cc2e661f330a898784c3efa1d3b0b9d8732c13960a3b0ebd8f72439796a3984068763294731e2110ef5c8e612b20a910b3c85be4f873271d0475570e6108e3df105238791c13f617fb040b8555cebb158398ac891744509948398aa282bbcacb208950f4887be417d616cb0b15823ac2b361e31053c85c143c695bd98ec485e7488d216650e7d8529c2b0e16fb057d8311c459a325ebaeccf404491955d98ee38289cd0c145d98a7d82fec39f617fb0a4b8285c7a0215e2b0ecc272c3c767b50bf6cc26f43ed61ceb0e658772c3a76167b207487df2f5b340d9040056b66100209bd0a5587dac85927d590ea482d242cf21f7d051087904a9b308bb054085f2c179578d98fb5873ac39961dcb0a65826ac2d565ed0a06cc59e414f209590a9c82a029eb309bd0f2f85d7c57da099b0ecd96d66399609cb0e9d853ac14f61f7d26ac829e2fab309bd0a3d90b249ab31d830b995d5663b9209bd04d9825742aba167f05bf92566397a1f7d28acd07241475615984de87ffc8f217e598f6f8777c187e72710f1f5d966658a4318ab2cc772413560c1b04548595429a21c84a52cc26cc12f608fb04c582dca84b309cb0f655f16662fa1caaae2cc772413661615057c821baa8b31fff2fc8591662b260924a22cc532c17961ccb0be587dac11765798a82cc532c15961ccb0b65852ac3e5672c8a7ccc5d5413e5779984a291f82af3309452f0859e663db61fdb04d682472b73316fd052182932973317271cdf82992a73314ab0b558732c3b961d3b0e75978429b3315bd0b02878142ef216d919805e66678be3eaeacccc795c13f61efb1166899c468116199960085cea83331d3b32d485ceabd3316d906025ba6615a20b30a74cc773c128a1f61270859a663ac20a80a34cc2d5413517a998a5887a5c2ff61c86a54cccb143b1a476905c658a66180a168505da5f266178e1778ae4cc28ac12561ccb0ee5826ac12762e0d0b5e5e266292e0a970e7d827ec29f6084705c39f2c46c997f1984ee8a272be3359a9218c5bc66137a09b304918748c3b99671984de826cc3fc615acad8cc567454856b198e48822a29633080105a49f06418820930a18cda7a4131a4fe92a0c93da410021dc9208c85f541662173106208724411521ce904f48c2ba82335e19250c824c2bc3308010ee48310439220b49045482aac13961e3b350cc78f42d794a19be0c82aac13961e3b0a9685af2f8331dc905a48752410e274198e74822a2a833080104d58732c145614ab051d85af4ffd217d505a483104f9117fe98a9682cc2bfd31e2b0f1d8c3129fd34f690ee498fa429560aab3df4c732c139609ab0f1d87af44c9a16bcb1f4c200411ca75a90ea485884150214af04d78e90c14761ccb04d58fb52d3d34f6904ba913a49dd151e984008772416921d49236487f04e0214ee98400877243d7a16bd0b6685b742e6209310bea827a4eb5208a904d58732c29561d490fe082a04295e09af1d21513a614761e3b0e658272c13560aab1f6a543a63d7a77690b5e503a6137a09b305f185f8c16654f69847292542eed31cdd0a6e923c2ced316cd0f5e51da6100256710598905a42e614b69b834828d49ad263698a6587b2c399609cb0ed58b7d29ad308013f3482aac2d5609cb0ee5878ac3ab60b310b9887634171a416986109b6a2fcd30b490ea48efd43c5609cb0aad9e9a2ccd31e7505c6519a6d4d27a698ec695ea417196a698f2d8556c399609cb04d5878ec85517c698bf38205c39f609fb0a4b8795c68021ee2a234c249c114e16650f3282b9439897069acd492544eb521d8d05c69aea4af516fa984de8778c15fe1f7cabd4c200416921d4904a08588415016ba985558272c3c7616bd0400854b4101a093136d4c590415014da9843487af2eb5314cb0f65996a6399609cb0ed594aa2b353155b156a8272c3c7616bca8d4c56f42b661da30bd185bf42fce08170e7d827ec134e1e571a008918413e56aa985e48211cbd427ca8a954c52ac147642a9b5a487af2f9530c010a7d8771c144e74a985c082de452ad64a98ee38289c16f2) (ReplayFast.packedGroup 6 0x1f7d0561936d417195db5846193ca49b6b155b04e5878eced8965b584de912d4399614cb0f6d874ec771a72b50fbe8230c9e52095b05ad85b2c2f960bdb05dd82bac2cda0a6d0b3c87714112572b584de82b0c171a095b05ad85b2c2f960bdb0575829b418061678a25ac2004137a1e5b0bad8776c1476098d05c6852f415060ac30fbe87cec11761dcb0be58576c17963b8d0406820b42cda0a81062085732866b5d8504de5f4d618625fd504b2820d43aca14e5047285d94163e14df042782fbc11966e350b2e98954fc6b08dd326887af2dc6b08010bcf95694509a17310598821bc2d220b450b4a908d418be7ba52bf0508d6179217d30ec487e742d660b970fcb8315c39f609fb0bfd8211c2b4e1f871c3085b24176a0af1234c57f56bf4a0c5f0600826f42b7a5c650bcf97854b82a5f9531aa85704677e0a2b0f158732c13960c2b0b958306c113614db0e9d82aac29d61f7d04418ebbc3e86168305418520c390616590a6f822143d4a0b9d242285dbc163e15450be9875542d660b970bcb87e5c39f616fb04fd853ec124e08a70fb385b9c2fce1e170bb382a5c170216fd0f7a823442a4214ad0ff8822243fba1c6505a482a74398a1fb10ed68564cf5223b56b1aac2004137a7c55054085a442e620a2b0b15878ac399616cb04e585cac3db61d3b05ed82eec155614eb1dc687df475de1f430eac855043c8214df04498a75412da0b9d24229895610be20c526e25f156137a14cb056582f2c399616cb0be58266c293608bb0f1a87df42a9616830e418537c3d4a67e4afcac2004137a1efd05fe827f42bfa1cc30efe8537c173a4845318a9fa542e62169105408532c159615cb0e6585b2c3b96152b0a5587dac16361ddb0f958576cf6223b8d25325fa5610020c010ade828ac2c561e2b0e6585b2c139614cb0b9587f2c3a560beb0b8d87d6c155614eb054097164f6221fb90bc085a44168a08390be682d0411ba085f0fb88a90c418a1d490b7e8be4417021c890f868774c172e0c390e7d85dbc122e1d630ea158c56100233bf0b15878ac2d9609cb0b8d853acf6221fb905f7820e410420a210f1c828e475860b1f3bb285dbabc2b164b0f5a876d468024e11052b8795c2aae179d0e7d827ec2ff615870f7d8791c459a2c1eae0ad1b9497ca17310b488cefc100209bd05408532c17961ccb0be587dac133608bb053c878d43efa154b049c8537ccfcb0b1f282c82e74908a17d33b7252f96137a0a2b0f15824ac399609cb0ee585cac3a760aab0a7582e6c3efa0a790f1a824e42a72154b058f8722429be1ee50be987524173a76e58b598213ce9a22beea372c200496ca476505408cefc2c561e2b049585b2c13961dcb0b8d853ac17367b11053c878d417de08390410878e414720a210aa582c7c2ede3ac30a6f87b94eecb17d30eaa96f64109d47658bac85a4453bd5b6585988208414f14b658400826f429960acb0ae58732c2d961dcb0515854ac29561f6b058d8266c3bb61f2b0aed85cc416620a790b3c9ec443c6a3b8d0b488208418060a030aa58537c173a48452532d4994e4cb08dd05365499610be14f110628a7549b895c658400826f4ab4a1731059885a4411a20a810a6582f2c399617cb0f2d822ecfb4a08c320c457e96f94a179f2ad285cc4166216912ae29ee96137a14cb05e58732c2f961e5b045d9b694fb4b1f7d0561999a2db4b08c333b85369614f25ac90ec655696137a0a2b0f1599a94399609cb0f3a8532c3a76155b0fbe8230c9e515ea5b262959e413c625012b52c9cbc6d6d66a584de828ac3c561ccb04e5874ec2ab60b8d3152c2b0c11861f7cbe52d98941456162b0f15824ac399616cb04e58772c29960b6b060d87b6c3fb61d3b0fdd87d6c155614eb05cd824ec3c6a164b0aa58537c908a080104de820f4ed8a085f04d6821744fea4dc50ea482d243c120909054087904188209411d7787ee42cf21f7d0e69874e413fa161d056887734185a1c84b312c2004137a1731059885a44c9a208d105408532c159615cb05e58732c2d961dcb0be5854ac29561f6b058d8266c39b6083b0aed822ec3c6a164b0aa58537c908a76c52b628217c135a0acd042e89fd49b8a0b490a789ec443efa71490f0687a0c40e14dc584279d716459a3f96aae2d5f84100165c584ac82a4439f179c58e68822a2b38b0a3905405a71610020b490ea4859c4591961c58a7d87bec39f609fb0a4b8795c491976c5846e95b16107a14bcb362c7724165215b70a3b822dc3cee308d0bf28579412f61cd70feb8732c3ce24d28ba62d1a147b8e14aab262dcd142b6544c5858185f62f18b6b190540563162e620a910f489cc42e18b08dd2fb8852f2c18b1e3d0a5e50316295e09af1fb991f82de8b5d910fe253d162b7a09e30af18310c99a14745860087b043de21624b5a2c56ccf28a73458bf38205c39f609fb0a4b82e5c3cae09e30af187acc2d661e0b1ae05e5162b7a42450e7d8295c9c8a1f97042b827ec3bf60a970b33894229c8b1eb30b598f284f48a395704f15e9162b7a1d4d322285532948b15bd0ad987accf08a16b2a122c56f428ce0b970ea6855343d6616b33222c740c3c8616fcbc22c564c3d262690b422c75c41501484584de85f943dca15e5042782c7c17de458526c2852ac395616ab0e6585b2c3b96089b0e9d85c6c39d67b11314287df4bb0b1c830b4187a929b0b080105a48752414e26d28a2c2c26f429960acb05e58732c2d9617cb0fb582c6c293608bb3d8887df412720a790e4187a928d0b1fff314287b0c29760abb0e658772cc25162858400829e42cf21e390eac82a02990b1deb05f58732c2d9614cb04d5872ac8d9168858e658306a910b17e531828fe5aa10b08010ed095c12810b14fb0bf38e244739a4504a782c525ce5c27d04ab82c2984150167058ee485f943dca1f4f0b4f8752428e20c09045458c164fea22cca182dbf4413e57d058a4b82a5c39f609fb3a82c5f9c14ce4504b282c28243a914505954683002f20b0a3d048e56416179215bd0ad98278c2bc6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cb10b4885cc41456162b0e6585b2c3fb61d2b0b8d976743ade5ea5200e87ab438fe176715218be4413f61f96aecec7de412b23a0f0be287dc2ab3b1dc9046e9eab43bb60bdb0e6585b2c1356163b3062822a2833b531d2c88820043b9214cb04d587f6c150208a90ae0853a42ea20b310b1585b2c3a56171b05ed9eab43b7e0a5d3c4e871fc141a15090a8e5e27618020bc90edf85dc47f2e20c5152187f1417022cdd17c88247c118209a90bcb8764c493a52c8ad8ec20343c7a098d26e4852f2a63b08010ee487ffc2f9216dd280e8732c29960c2b0b958226c1502441d04c88be342c561e2b049585b2c13961dcb0e9587eac2e361f5b0f5d962b412761c690a5e823c42d8a17c505dc8ce3c3d4a1ea3288685f342d1a56c50f1698072883b1675053682f6c2d96095b040682632a03b0a2b17c65807611121520a00ec5fd4107a161caff6c2f2438fe1f0915218269459ba169f04d485f4c16aa796ca5f6dbd14169173ed84008532c3fb60a810f04828342a396ded860e852f29bdb0a093c825d7b610020a2b0a5585cc418820b48acf6c59c41692096d10e8872aaa3db1cdd0e38879b283db08010515852ac16621fc10ea45dbb6106a50ecab76c2394bf5a596d287687af42d7a3f353676999b439961f6b3f3698664a5516ced84009b734150252a91baa8732c2d561d3b0ee5931d439d647cca876c275417aa308d1fb9825ec3af61ccb04e58796c2e767e6ca3b6c532c3d961ccb04e5828ec3af61ebd2be685af286db097b3eb6c78ecdad95d6d8ebd9b5b63d7a16bd3ab6c772413660c3d051e89552f2db24852234565b629960bcb0e6585f2c3ed61e5b045d9f9b6137a4c753d3a829e43b1a566d85c187df2ccdb08010ee4826cc13561d3b04bd931d4611a1ebd0b5e991b411521edd0a3482dcc3d16506cb236c20043b9209b30be4857a491e2080b2836c78d47ee61d9b2fc6859e2bf5b0801051d878ec399609cb0a65874ec29d6155b263a82e34b15a167931d6c5504150143ad840090e34c35a4a0d2d26828ec3c76093b0e658272c3b9614cb0aad824aca5ea0a80b0d6d24b4100141ada0969fab6941a5a4d051d90724945976ada88682644788166adab38949328d5b08091d615eab62cea7264ad56c79649b216aad85a2879bc12b20a910b988dc742df17cad8ee48532c3d961ccb04e5828ac3b56173118d282cc2b15b08010a758556c14f21e210ec6582b6292e0a970e7d827ec14ae1f973b96c7e746da1572db8a682002ce5b080104d5876ac399609cb0fb58796c3d960a79249c87632fa5b08010a7285b0c171a15410b3c554b63b921731059887244f389592d840090e34925b730d054087b2cef9a5670a096dbf3498ea4a2d2b16826acf45a6dccab16d00b4a85a097b3d16c25d439961e5b05c6528b6137a0a3b0f1d8732c139614cb0aad9b0b69e520b8d0f3a87df2a85b08012016825ec3af61ccb04e587dac3cb61ecb23e682a02805b1dc904d98c2348f616fcd8b9d981c4ef9b09cb10b755f363b9230b104d951f36100209bd05c6876342c1a1e21053c851e4106a0a03303887df2db9b080104de826ac3b561ccb04e587dac3cb61ecb0b9d82a0498ea0b8d0ec6858343c424bf4b766c2004e69a5a4d3a669ab346b5e09ab2966876aad59b080104bd875eca59b1ccb04e58796c3d96173b0540931d4d47174cdafa68d6bc12f61d7b0e658272c3cb6173b263a90334c19b0b7505c650336137a4c75363a57d36137a09ab0ed58732c13961e5b0b9d931d4171a418905ba87df2e69b080104de828ec3c761ccb04e58532c3a76155b263a82e343b1a418904069a5363efa0b7505405c536101a1d8d26d28796c10421ccb0a6d87cb29c9b684d0a658732c14560a3b28f0969363b9209b304ae855742979524d8400826cc12e61eff0aa5853942d864a9919629c1343c561d8d251c82a02d09b6b0d2dc690e32e09b08013bc685cc453be1e2b2fc6c55041396155b05c65de3610020a410b20859e4b5920b8cadc6dda442c5616cb0fad85a4412ea6f18a1c6d2634941a4c750e9d85cec399609cb051d876ac3af6598d984697fa43d79498d84008772413666a8d04ae85574297a1e3b049d8272c3b96155b049582e342c821730b546c2004137a708d041a92a64658a0a2b0f1599a943b1a1ccb04e582dd42a821d3b0a7587df417061478b846c2004be1a66a50b208550453bd5f0d840085cc495320a4104ea82f548e1b3f730b3c5ec3614563d2f2e4c5ac3610025d0d05405cc36821a6af50e65874ec12f6400cae86c26f413666c0d2506904342a461d2319df828ac399614db28065c4363f8a1f58a886c26442dba0bcca086c772498ea1d3b0b9d9a944399609cb0515828ec3af617311846936a2941b1dc904d9825742aba167f0a5e9456498e96c0db57a8732c29b61d3b04bd826f4136653f520068548c3a46500d8468820343e59400d8400826f4611a4a991962878accd4a1d8d04e5878842c1a14eb25fac7df414061478a9fac77241366155d0eae82344101a172ca6fac772413661f290ff282054182a0a150b0a824dc13ee1df70ee78567c14be1e5f04af85d7c3ebe0c290f14821cc38e6174d3e9a5abd610020a2b0f2d94bd616620c210ec650bd62a8a0b450bb7821bc99eb0801347a82a04cb8a0a9105f58d1042e6168f5851c87d441662260f0f82583d610024c750e9d822ec399617cb0515877ac17960b3132e2949d2b6eb567932628278cad4a248ca9bac552cc4ea1e351eb3874eabaeb49610a335b5d617f62a0130e25d5d62a961e3504cd8766c399609cb0e9d853ac14f642752f08585d63a920b4905108790415016e758e7582bac3b9617cb0b5582d6cf4d17a7584de87dac3cb64a758b3c8280c171952758fa882a02c4eb3f8304de509d6137a4f59060187ccad8eb41890fbe531d6c54a09bcba3ac52ac3cb67a68b23ac200411ba167532da9ee94976a1ccb0f2d8776c14761dbb04c682e34297a0a0d056185fb41502166d0536875c411254bb584de874ecbb6a) (ReplayFast.packedGroup 6 0x9390a69856928dc70bb5049282e9415896ae384d982dcc3e260a55157358b8e2cb21e04a171c52ac3ed6147b327182d242cf21dc50f995938e2a5614ab3ef05e38e2ba60a4aac71c272c2e764c74a471c2f242b66173d0fb485c2c17b97f6384fd82f1c16f16f63842a830e43c6a3f73053c8266c83924c74adb1c74ec2e7608bb0e658272c2f9614ab0ed582f2c8d916d638e6e871a29ac71dc904d9906e4e4f209cb05b9876ac3b361e55259c5c58e3b9217a9043482d0282c71dc904f485ba42a416e63b0ba820029cc709bd04d99f68c2c9608cb3631875f416fa0be305398723c2f7a1c7d0bff85394fb056c6384de826ccd0c6097d0abe825cc3a1e66acac31c760c14f16863bfd18539411fe1e3f04c782ebc82597fa38400826f4b7461fb5043a87b7c3c7e098d0b61935c2b74773a30f0782cbc835973a3b1d182ddcf88563a3a09692924131d7da3840087724b58608810a4085ac43d6209b10ad8876c43a5214d70afb8243c3a1e0b0f0e4782a3c2a021fc905149670c2aee76ed04de826ccb6460a0f339194c8c3b7a0ac33d3a9df0c3cea0b8d0e658272ccd4a0b5b05b5874ec12f6169b0ecd878ec2f961ebd057582b742cf20a7914269d4e416e5672384b285394f786098ead91ded4411ba16751ca0858eaa64709b325248263c2fca5923263a874ec2e761ccb04e5828ec3af66230ac91c26f4cc461e5b0aad8732c13961e9b0e9d825ec3c761f7d0f5e9cf0c2d79662384de82e343b1a0bf524118732c11361d3b0fbe83034170615830b07829e42b4a14eb0f7b8272c80461e3b0fee85af290470a2b051d99da42e61602385c1829e280471f9d0be9876243d3a70510b595df0e137a14eb0aad929d28f87360f0b5e5ef0e3aca17650f7b9cd0c2ded73c384d9906243fea163d0aad9369416e609cb0b1c824e410161d9b0aaa878d2b38709bd047282d24295616ab0e658772c3a761ceb0ead931d42cf20a7905c6876341406566cad61c2004137a64c30fda821d43dbe1ddf061f9730e131a1e5b0e65825ec611a32c4b261da10c13ae1f7705e782cbc2e5e14af0e57826bc2b5e7c433d2182594106a1d65047285d94139e158f0b679cd0cfc6a1e2eb9a1c300417920a5d0ec9857c4418a1eb305cb85e5c18ae1cfb0b7d85fec108e1f670f9382b9c3f0e38610b6485a243b12098904d482eb417021e9518af857b2f48747e10fb5853ac399609cb04d5825ec3c76598cbe21c2ebc29ca47e12621c7dac29d61ccb04e5826ac12f658438f1d900b2d08740430ef185dfc15fe592cb021c5f942965404384de826cc9c9a0be30bf187f8c10260a730b39829dc2d1e08df0fbf85bfc2f7a0bb32b819b60afb0770832f415760eff7a1dc8b6c1c20043b9244833941959c4150216910b98828ac12561ccb0ee5826ac12766a19045457a0e100216c30f999fb6428f6167b0e658772c29961d5b3e9682a02e5076c830ba882cc412561dcb049d9a862d9071dc904548234472595483bda889744f55944838b6e87af4b107093b0ee5824ac5f197083840085b0c3e667ed9053c859ec3c421dcb0ead87632ae07154b04ea82f54106a17ff247e85514168a09ef0eb79f2b499ea40033b0187a442e62162b0f15824ac2d9609cb0ee587d6c2ab6093b298e825d42dba098d0a5e820b42b997603840087724a8060a810fa882cc4725a0a2b0f15824ac11521ccb04e58772c29b6155b049d96c72a8070801050082a442e62162b0b65874ac2e360bdb3d5697672800708010ee4907f4150209593af682a443996173104d58536c2c561e2b049585b2c13961dcb05f582aac29d6093b04fc82d243a927c190fdc821c4160a08a90b74852f4399a08aca0fec77243ea20a3920f691ab41662392d0e65858ac3c56092b04548306c2d9609cb0ee587a44150a1f5b0555853ac12760b490fdc85ea411f20bcd0b16852f291fb174d3cae82924b17a777d0ee4907b4399609ab30285ddf610025d7d0af28247c97da0a7105408532c3d961ccb04e5852ac3b566704aebec20049aba178104ba967b43b7e487d0fae925f4399675eca4bec7724179215bd04d587f6c115214e926f6871fc2b3a2a4317c88b3742f2e09a90b7d87c9c2f4e0ae7263e92fb4123e1d930ef89e1f298fb15bd0fd8829c4123e1d933c3ed4b243bda17030efa521f63b927bbd0e3f93ef439967fbd84d587f6c9bda08a8a7dec52ac3cb60a3b0ea49b7b413197bbd86008567445222a4317c888314565a2cdd05cb85e5c3f2e085705c0873ec2df609fb0efd8281c2e0e0b470ee38289c124e08a70b5387d9c2dce1de7048b87c5c14ae1687056387c9c2f4e0ae70af38785c16ae15a70bb38541c2e7a0c31050887ab4bd4a09e305bc8c8bab17b15a90b6e9d5743b7e6f3d36ae8764410e27c5905a45bcf6100215c1050082f242e7a080d216e8732c113673ed0e3f85674ac7a169f0f7285f4c45222a4317c8998f459ba0b970fcb826a439f609fb326887e243f4e16e70bb3852f43d5a1fdd2eae8278aac7b160904d2598f618020bc90ade856cc45222a4317c88831459ba0b970bcb87e5c170209a92c54873ec2df609fb0ee38249c3f4e16e7052b85d5c104e1f2705738579c290e15a736ee82b042bea14c10b7e822c43ba61e190b0c820643d3a378d05da88f446f056ddd8ad985cf4cdba0b4925f6872ac123e16cb0ec982fc43f561ded0e3485f7429220b910b858ea443ade4d99057159b762b66173d0fd8851c4123e1d930ef685f742e166e78a16ec200429561f6b0f2d828ec16921d4904c6852f4ad8a1fb10a3887fc414421609053a87f7438fe091f0fdc85a7c2b3a15e50b2c85f4c5236365f11489ea44172e0ae30e7d87e9c2dce5d5d91e887a72dabb080126aed8da41501755da8f6871c417b6361305a45e57610021dc90fa785f94833a0a010bc0911742f9215a90b6e87644a03a1ccb0b958226c3fb6625d3d56825c42fb633130e345897618021dbf052e8fe5c418a0b810b9082c84803a5feca22ec5cf4ab3a1dbf052e8fe5c418a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42caa0e5d99a481997ecb84de825143a620a2b0f1599a94399609cb0f3a874ec29d6155b0fbe931d4c0461d8ca165d88c413657ccbb865826cab9971dc904d9857cc16e6163d055e87d742dba1f0b045487454eb2170cb8af987654a78160cb8ac782384145d7f4b85249d712be977ca93554824d43aaa4fe0aba5d4ccc186215b9044c82514b2e6440b2e25879743d6e090f0b978297c13be097f0fbf9152c9cc60b3ea2a5c8b342a9e08e52325873ec2fce564b227985efc52aa5d713c1896d442ea22c1cab25dbccc91a61ceea325c2e5c3d661d93050f9478414561e2b0e658272c29965992ae25d0e2c2bee5ea53262959e429ee15e304f185644509a14a306318dadc1456162b05cb8732c2d961cfb060d82fac14ae3b01184085bdc15ee0ad122398e204e6861ef6a1c5d322c151a658b0ff2878dc9cc5758b860085d04c651658b840087724bd4a64c52b3c8578c13c614a306318e244172e1cfb052b8c204d5e61e110488854442bae0bd70a98828ac2c561ccb0b658306c17d61c85056a9e9e29917770b116685e7c297e173f0b9b874fc3f3e5ea50e379422e509a608b8515824ac39961dcb04d5825ecdea5770ba48597a94c98a5b752b3c8acb42bc609e31c4882e5c2f2e1cfb0b7d8295c15ce15e70b8b8a5dcf416179f0a5f85cfc2e6e6fb2a485c2f243d521f9f3305873ec2fce59050b4b877ec298e1da712065982e3e8e09a712065e82e18020bc90ade856cc2e7a58d30a5495be42ee608630bee8240c44fa72b11c575902e2e1a0b80a205d2bccb7e662733f99971cc149215e304f197a94c98a6b4522398528c6d6e49330bcf85cfc2e6e5bb2adf9c2a34c7e615f7223994fce14923f96b1f9c20043b926af30b8087c043c2209110f1b856dc28ee16010414854c4bd4a56790b158575c2bc609e30b658528c6d6e1d2b05f58dcf476021cd70a789670ad5e74df5273152bce2b661ef30f5b8243c2e5e0a5f04ef825fc3efe08f32c7990eb4167d44f38a4b914cc152d58f38600856f49e0a09e32042873ec28ce0b972122875342a9a1eb30b5987f9c182e16f505218764c2df61dfb05c08529c112e1d97059387a842d42170d0bb1858cc398a1d550432565ce180215a10fb082d84c4e60b3f0aa793c1413c640850e7d8561c28ce0b970ea6855343d6616f5057682e042d425160b139d71ccd68a3f970b27571ce179215b3048a854543d5214f32359511ce10021dc90f58826c42bee15772f52853dc12927fb39d6a8a132bf6729552f8c5becebd4a64c52b3c8578c13c614a31b5b96ece172e1cfb052b8c204496e79b326d99c6cc2b1e66b30517536ce3b9209b304ae87574b0720a6ebcd9c2004137a08750a3a8f182e36741b333599604438dd41b385c785e3c2b22284d0568828ac4426295eb359cc6bcecb146b38600856f43f3e7f332c828278c2fce1fe70e7d85bec28ce0b970a538765c3a9a154d0b5985bd414860b810b8687a842d427532b059c746c3e3624e6bf99d59e4fa0a1f9eb799c56f42bc609e30eb18e2442dfa17970f018240c2df60ae71beb54cce29f60bfb0e7d85fec292e0b97050b8c9f2ea6708650b19554ce110e14872299c73ec13f617e70fcb8be42926709b30f39851dc297e1f4f0f8c823849cc56e33851d9164c3c75763384ea82f54611a32d704bd85dec399617cb0a5582eac8d916233853882a0284672ed10e5e5f0ce3ffe174f0b278293cfb4574338ee49474cfba65fd30e65826ac38d608a92b76854fc14120a3d04e8877a2bfa708010a55828ecc9c61d4905009af4cca0a41ad0a9f5af4e3b9208a90ad585b2c3e565d710e445f74e10021dc90b2a822a413561ccb051587dacc9c61e41062087ee42e0a1e30a8e9c30e410aa6ed2a0e9c200416925d290ea45bb4e100262d30e65854ac29561f6b04cd82d243f721e350ae28790429e162d38ee4826ac2a36089b04548302460c608c52c949624c3d8a1fb8ac69d93144dba5904a469cba6c565e0a2b04958732c3b9609ab37a9c24ec80594f538b9d829ecf6a557538f4c83174a2a60ab0bda9d89d43e655b538f7d92f44dc914b53860083174a2a60ab10e5882144caa61ca1045085744e982154cb2a9c300417920b8137299b92410321eb5108f5454e110e14870e7d827ec29f67504b729c30047dc20bc8bb29c52542d460c0ab329c59e414f217592ce25694e98a6147b0b3d879ec39961dcb0be58532c39d61eab2f715314e137a1f330b998284c18061d130529859e4a7321ecf3e8982d243a9215cf0fd887fc415ca4b990a9255e4e737e1726b3c9c3184cd31479384de826cc3a76097b2f8952e4e2e76627520dc54e4e3a761ccb2d6c50e4e180214650e3282a842d714d938f1a8cb5c13361d9b22c9c732c1396599384d582aac8d914993846082f62e32709bd04d9876f42ca60b7331dc825ec3af6177b0e658272c2f9614ab0f6599742d52709bd04d9826ac3b560bab0e658272c2f96147b0b9d85dec2e661f332249c244cfe25789385d19878ab127085539895a24e132a1e9304925c24e3cf640930be587aaa812765052fdc5fc4e3a265f1385b98594c3ef94f1384de8530c2e861f7cb389cc9dc643d47138aa985ccaf6270bc90ad98312c12321cd4b989c78d465ae1d9b107693612fa2709b30fb5873ac39961dcb04bd859ec3e66173304a98754c16e616133f6c5444e9dc615b2b089c26f413661f330b998744c122609530ea99c2e2cc2708010ee487ac42b6214f70b7b879642cf229b305e25084e137a09b3049182c8c9bc61e6eba09c760c3ef954138ad98311c3c8e16fb0bfd87d5c2aae0a4b04f95404e39721664b009c86fc147540138ee495f8c13655fe38ee4826ac38d61de9045455f8e187a0a3d1ffc51f8e990a5aacbdf1c200429960c1b0540828e4290953e385f585fac2d9609cb0e3d85eeceb714de38b0f8ae3cb55a7c390b3c5178e2ef209a90be3877ec2c8d49e38fd183144f5321ee2b0f1c2654fe3141e38a5587dacbdc70a793731859e29dc7174b0ea5827caadc7) (ReplayFast.packedGroup 6 0x1df4a483c2f242b7a15b305da92cacaa561d150f4a85a54132a08ef1fb98cb5c13521c6f04f9956e42a7a09d30ab185bf4d2561efd056298564ed723aeeaa03c2f242b6677fb259587a54132a552b0477826a413e608550a9e8274c2ac6692b0f8f5dfee3fde1cc5337d82414ee561c6f05bc87964c7f60aad209558fee2b7a15b32afd823f43ac60ae305858218aabf715bd0b7e9d9ec3dfa545930ac8732c75de16eb04bd823ac3af216cb05f582eecb55a16a3357159bee3b920bc904779aeec10aa165504418774c3e3e59b10e32820e43f1256b104d48732c2b523636a27dc20042e620b310548949d291f70b43061182f0c13867b1b047285f9c3fce0817060b873ec2df609fb0efd8741c398e1fc70b938269c172e1d570f638529c3eae0a4705e38795c164e667b0ff79d9ecc2f60c450b229aa6c11dd617ba8758fdcc11de16793b958796438dd767b8f6a82754f4f5667ba59585de497d57a7b8ee4826cc3fde1cc535dd82414ee561c6f0f2c906e42cf209cb0fb5823ac39d61dab04f585fac3b361d7b0e6585b2c3b961d790a8d85c6c2d565aad25c8822a418aa09551573877cc16e56bbb84779afac9d7573bb8fca824d4aed61fef3db585d94a1d60b150e375d6eef8e251bb14c88295c2aae1cfb0bfd8269c3c8e6470a8ddc2e5c3f2e1cfb04fd8211c2b4e6470a75dc21543e3d76bbb0568b374fa760b970fcb873ec13f60927045387d9c2dce0a570bab8569ca1361dad25d587c7c3fde4f6b04a29bcec7ee632d7176b95b6c16621c6f376d9dcac11dd6f3b8ade821548dd608ef3b95871bc3cb24529395c87ee4c2b208390f7e8cc04abb17d3b860082f242b7a173d0f5985acc6da277db27a285f4c3ba60a570b2b8795c12ae4f6b0f8f85bf439f616fb04fd877ec3c061d030e838559c16ce09e70b1387bec12ce48e3365882514e0760855047787ab4c9c2174105b482e043ca21df925585c0ee2e7a2ed70b9885244c9c21eacafedc2cd470c27c71166e5df6e2b7a1eb30b598564c78417bdb8ac387e1c39f617fb0bf38295c18ae36d0a1edcd7b4139215891ea88eb446da175db860082f2415c63fb10b4285814eb16096931705c76e3f8e08270e7d85bec14ae17971b685bb6e10020c390fa897782adb70801058a879647ee632d7176b8f27c15020a910b9858b6e100217e70ff38205c182e0a170e7d85bec13f61dfb0bfd8251c398e1fc704cb82e5c3d4e1ee7052382f1c3cae14e705fd8bfbc3d6616b30ed68284c18a617d30ee9857cc3e3e759b0e3782c543cb23f73196b8aeac43e63c9f34225e56e16860c2305e18270cf63617e70ff38205c182e0a170e7d85bec13f61dfb0bfd8561c128e1cc70fe385c9c134e14a70f5387b9c3eae0a4705e38795c164e14e705fd8e1843b5a2c1f04a29866c3f2a09352fcd87fbc2eca439aafcdc300417925b9b05c082c84f0d616c90faa8ea02b7370c010fa0823042d9216250ec482b1287371fef3acd871bc162a1e5923865d66e1802599b0bbc9e1aceb160b80accdc300417921f5528d4981ac1351619bbe3887454a1364bab27b587c7c3fde4a9b042a91bac11de72b9354dddcac38dd4a9b9fb98cb5cc509529b8af887a54f1367b1b0bf38205c39f609fb0ac38269c148e6ee0bc4dc2f24548626b9166e8d4c42d91509b8be98762438ca16c9051287312de370a2b04958732c3b96097b05cd8cdcaf63735150ade56c6e2b660b970bcb873ec2df60a5704138d48afa3715bd310d82f0c138616fd0bf387f9c102e0c17050b8c11439f616fb04fd877ec2ff6158704a38269c39ce1d570f638589c3eae0a4705e38795c29ce0bfb1c30975aac4372a4317c8982b459ba0b970bcb87e5c70c21cfb0b7d827ec2e0e1dc705138799c14ae175705638759c3c2e0b570ad385d9cfd5557eb8ad985d542fa609f30b49872cad7d717d321c952fae179215b30ec9872cc13a617d304f982b14f1260995344987894176a0a6905f8962a412a2252305ec547ae17e2165904d482e042cf229df0a74857043ed61ccb3be551bae18aa72eabd75c2f2c127217cb045d87df2e5d71f6b0a758732c13961e2b059885cc411a277caba75c30043b2615f1377085b24175a0b210af685304170150eb84008cb5c7ee61679053c87564b3894f6b8eb285d943bdd576b8ec9857c48dc61cb2bdb5c3004eb160b810bec82c84180a16c90fd185bc47aad5d6b85e4856cc92d60bb5046a87d5413e609a90eee85bc48f55496b860082f242b660935227082e043e8214c10b64989ac175a15ed0f76822cc1216327704f9826a416c67d28b135c2f242b6668ab0f448762416f209a90f5c82e5488d754b904f95e1ae180215890f90872742d3a17d33d89581aeef5616c923d582c842ed259c905c05deae17921cf104b48d1ba8f570c012970823a2b7570b151fb99cae297570bc90ad9824d43d2a09952a95826a413e61e8914185d6ae13ba1693369c596ae179215b305da908d411aa49ab8faa82b1413e609a905789a24afd57173d2ba59a2ac3d5a0b79209555aae179214d50baa9bf82f5570c0105e4856cc126a54ab04f98535413520851167985a04eb1608310458552ae2f4623031291830143f2217d8b455c2f242b66772b049a823543eaa09f304d485a4c2f4628ecbb95c2f242b660bb50aca876541352579104f952cae2b661d932e9582ed4aa5609951e0f574ae179209353ff0534ae62be0bf10ef6554ae179215b305da87a54132a75c8b495c30043f121e9d34e48728440a1412b8600856f42b667c2b0fb18a5dcc0561d6305b185bf413e609f504ca827743e0664e10e6085762f85715bd0ad982b8c2b460ba30b7e827cc3ba608d50525992a452ae153d05e8540ae5cee09a8b015d8d842b79402b8ec99bb842be27343049a8b17aef9708010ee48532c135678c4bde5c20043b921e11048885ca42b6e65cab1e5c2e342aea40ccbee5c26cc3d7a16bd0a6e8b4c2eb976cb118225572e3f460ae2b2e5c25143a620a2b04958732c3b96097b049d9872e611a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50b70e3782254508234eca83bc3004179215b3041c830e43e3e175505aa827cc135216930eee87c2c3ec62221044682e04106272b10bc8822c2bb6f08010eaa9a2ac96561f1f0e3787fbc162a28f3196b8aeac3c726232a8dbdbadc3aaa68ab0f8f9175c38dd6eb7847785de49e6e1f6b0475853ac7ee61ccb0b658272c17aa09ab060d87eec12f608fb0fd582fac17761f7b0ecd878eca16e1c6f0a4a9358c13a234eca85bc56ccf5561d932b55827cc2f467ccaa79bc56cc2cf20a792adc8596418721c6f0f8f830142eaa4a40a99bc2004137a513704779ba6414561e2b0e658272c29961d3b0a7587df4cca609bd05fe978daa26f1d55345587c7c158a5f56af1bc56cc2e7a6e990f158272c29d61fb90f56830e4eb564f990f8f5c8def86e44e7049f85674ae957c378b27982b413c61d633d868acbc11dd64378bf387f9c102e0c17050b873ec2df609fb0efd85fec120e088705438561c128e1cc70fe385c9c134e0ba70e7382e5c3aae17470f638589c3dce1f57052382f1c164e14e705fd95b5a8baf1dc920dc9cae4b75609cb1fb987fbc3b5608950ec992cacad5608a90a7487352adaf655731ab82d0c178609c33dab8593cc5ae49e7049f58b5e2b3a57eb0f8f82b14beae1f793455823bc18720a790fb5853ac399609cb17b1878ac3ea214d13be585cc2beaf1c6f2b6d87fbc3b2609250f1282fc417b17b578fce9e45cf2b65d6b047785de4e7756357ad8c824fc89ce164f0fce9e45ca5a262db0ff75955efdce164f34ab96c6484ad69578ee4826cc16860bc3392b871bc837209cb0ed58766c3c761d7b1846878d4292a089505b990244115172578fbc99e5cf8ae4257a273824faf8af159d345595fac11de1f1f061c829e43ed61ccb0b758306c5ec61579044282d4418c614b10e589f1a493c670290ffc9f8a2cf2f0bc90ad98538c89ce093f0ace9a2acafd608ef0bbc87c7c187216050602829e410a21f910fb5853ac7ee609a90bec8732c13960bd50a6a8764c1356097b0ecd878ecb99609f2b34bd925c108e0a470e7d827ec172e08173d8d8b374ee5a159d0b27824fc3e3208e505b09139ac92f6ee705a182f0c13867b1b0bf387f9c102e0c17050b873ec2df609fb0efd85fec3a0e15870e6387f1c2e4e09a705cb8755c3d8e14a705e382c9c17f608992c8b856848a2e386136a35145eda8e79178fce8b07ab22f45e7049f85674f42e164f3ae58e184f8e2509b294d9f46c3a2a0ac50ff793dac87cd7a1784729c85c176a1d15247d5c85e18020bc90ad9852d4a02e4beb0ec982de4396609d30be9827cc158a17a3344987894ce2651eaa80bc7fbc398a5de728f0826f41456162b0f159bc6c399616cb04e58546c3a76171b0a75829e4de2271e6a1f3c23bcd77650eaaef3c2f543e2a3ebf14ef82d64e28223eea2f3c5eb483ce164f04729279ed3a251e6b8f3db0a43ef951e794aa8a7d42d7941e78fce9e56afdcf1f9d36588b07addcf4f27049f82264ecce4ae70ad09b51c3f3a2bef1b2f52b9e81ce15d50472875942c9e1f1f0fce8e184846a3dd33ded94b44ed7544e7b4e89d59c17aa1ebd0b5e85374799a163d16265039e82ce5b670b2787e7470c2772d3ded90f6ca3761d153b5d56d9e100269d13ab382f543d7a16bd3ad49dda4399675ed20f682a02eacf09b330b387af42d7a14dd3bb48f33439962c4d04cd8bb12c2cf09d521e85059ea5a21f9d3e199a74452aa7b50bb33c7fbc2eca4c670fce8593c3ce20b6134e882d2429560aab0e658272c13561e2b38625319e2b667bdb37d385f9c39f609a704cb82e5c5fde1eb306298542c176a5fdb36a39129adf4f36d105cb87e5c39f609fb0ee38289c124e08a70fd387d9c2dce17570ad3876b4eb4e15a115f79b51aeb4f0bc90ad99129c3a2a14b53553823bc8d4e1c6f0aca87654135209f304e9854f4153a149d1bc685e24291946a78f2c8d7ccb94e1f1eb553ddcac38de0b790f2c9fd1cb94e6f3b0f8f5729e2fa6509b3a948593c107278d90fdc5129e176a5fdb0b27879c4d3a229550f5e85af4169214dd0e6e8f23491e14f278bd685674418a229115218be44ae967bdb38ed82e5c2f2e1f970e7d85bec13f6170705a385b1c3b8e0a2704938229c3cce16e70bab82b1c3e4e17a70eb382b9c3c2e171705ab8569c2ece4d470ff7873142eca08993ea39d71c176a58a9301382414904e0ae328138528c38de64a90f2c82c5416a26c1105985209e2e7a602b0f565409e2e7a7886b013c7724179209b3047785de4cdf65b470e379ba6414566f1b0e6585c543e2a09ab04bd822a416e614e90445826a42cd25b1abae3c7454296a0801060082f242b7a15b33ea39e31cee5615950eca823bc2ef266fb04d4827cca1d63f73196b854f413a6378d052585bf43ec629770f7e9856475de16590eac87c0c140a0a81056092ae2f18f1c6f05bc96d1cfe8e77fb0b278b934d962621abfa3c56f47ee628f330bd914a4107261590ec287bf466015b47847799bec6be628f30f8f820e42fa659b0bea3c5684a7e66d4785b08593a9a8f1d9334a39e51c2c9e386120155e51e3e320b6130a35a51e11ca1d650b279cd0c3e3d6147bcc382b5413aa56470a5a9501cddc2164eab23c56f42b66173d05da962a4988e58872343827cc2ef248870f5685bf43f463a0aa623c30043b920bc904d9856cc38de658704779f2b410aa1e550b2a913ec3e3e0a2b049585f4c39961dcb04d5825ec127608a905b9856a43dba15f304d482af413e60be91de68c2dc2cca1ea1114d5961e2b7a173d20c35e61e2b7a173d2483852d4b152728723439061edd0e16fd21b087ab2dd0f1d632fa59576417e208b9162f51a1e2b66173d2c43827cc16c67886b943c56f42b66173d047785de4e10e1c6f244385bf4b10e09f30ab19e21eab961eacac43c5cf4f1261eaca443c768cbd3170878ee482f24136615b33e56913ec1456092b378d8732c3b960bd50a4a822541356097b049d923c411520b73055e853a411161f5d04d4827cc513a4d2b0ba68b9dc1346) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76df8a5582aac399609cb04bd878ecc3956adf8f258252c13aa0bd5041a9bc6cb1897cdfa58c947a415016cdf8ea787d3c171e1cd728455937e3aaa4ab0a26fc275417aa0835051a8c23465ae097b0bbd8732c2f9614ab37afc2eac9ebf1d49381782d22aebf1f81054059d7e3be208e8a3afdef6c87b614b52fed5ad7e142e30450bfd82fecf961635f8f3085e8415017d5f98228c5fc56fe244ca6afdef6c87b5755f84c18258aaabf1dc90adc9c17c2a8a0b450477871bcf95a44fb0515878ac12561ccb04e58772c13560c1b0a6d87eec12f608fb25c9824ec611a6c5f0a4a9bc6c2caa378104545b17e3b9209b305b987954de3608950454923c429a236932ff15c17e1002452f0b279b67c13aa0bd518468fdccde3632d70bbd85f2c1756539f0b9882cc4148257e0a9cfc7ee410025d9f2a9682a02bb3f249f04005b67efd3e09ab0ed58732c13961f6b051d851ec2e7616bd370f82afc2fca083d37a75fa7eed3e1ccb0515828ec5189769f84008532c1856172b0e3582dac2a36089b0fed874ec12f6652f04e5820ac16561d6b0a7587c6c2fb617bb053d9b87c157e17e537a79c47cc65e0a01318f87af412761dcb04958efd4100209bd337787df4793e155905ac8927ce7c1631f840087724eada17a90b5e822a42ee2093b0a8487eb43b961e1d0495830841661711f84009c9bc3e3e14c539779687c15016e1f84de989d4bc224f530b99829e4f43f0c033a095687e100209bd04d9878ccde9e4fef0fdc859e475de0a210410878843efa15fd0efe820943fde7343049f855b4eada14dd0e6e8747416e60a8b2ff153fbe100209bd2af79d5b42d7a093b0ee5824acebde43ef0fbe82ff4b6c943ef84de854e42a1a0a790e4187472ebdf61ef0400557be100209bd0f5e824ec3b96092b20f787df4cdde61ef8fe082cc283df09bd06018280c16b2156d0ff79cd0c127d66ef84de854e42a1a0a790e41820f43a3972ef8400856cc1402666f055f9bd3cc2de7b6f0aa0829042eb21d5904ac87fbc38de73430b4a824fc8ede156d05098224c2be609f30baa8574ca3766042a3b7ddda45e5d7b6f8ee4826f413661fb90b3c8ebbc3a721f7d0afe877f4104a1fef39a1824fc2ada77690a6e8737416e608a904aa853443bd1616f8ee485c24147a1ce90b5e824ec3b96092b0598599be137a62752f0885ccc14f217593a095c9be100248af05408d6bc2c76153b0b6585f2c3ef6179b383782afc2fca406f37a7874247d5d706fb13a978442eb25f38a037c26f43c6617e537a79eabc118a306304779aebc2eb256e30fbe5aebe3b9209bd04d9859e475de1f7d04fe857f43bfa69af056a8295418aa0b7304549c58c181569af84d9856cc3c6a09a50e8a8234c16e615f30405827cc2ada08d5049f82974eb757aaf8ee4826f43ab25b0f0fdc8ebbc3efa15fd06128209415aa17150f8a87294115248f1252c874743a5a25dca457c7724137a1e390fdc829e417fa62750fbe82afc15061c830bf29bd3c16121d1d3ab69058c3d7a5883045458cbe10020a810620934bc147a2f2ea697c7724115217a934a8594be3c7635aea297d7f3c157e154b3ad4980bc3996172b04d5874ec12f662752b1782aac13965842ab17c20043a920b493817988bc15021e412a179f44cbc21622f84008772410120a210454829e42f522e0eaa17c20043b920a010f2087224bc2216e923e15c0be100245cf0ee4580be83c652a930cc989d2bf9f08010ee4878cc9e9e1f1f0f729bd3c17da74cf2ce78275417aa308d196b825ec2ef61ccb0be5852ac17561d4905a49173eca0a53b904545673e10021dc93ad491b3c3a920b4934e2994143c120a8104388790411527433396751b3e29560aab2d67c732c139609ab21b65cb3e135615ab0e6585b2c3ed6176b0fdc8ebbc3a7174cf84009d8cceb5250cf0e65852ac3a920b490f04988caa19f09ab04bd91b24155609cb3eb65bd3edc1e153ea7a7d0d3c2a7e09090ea4852ac15565b4f8e658272c1356097b0f1d8c234dad9434f84008772417da630f0af287fbca31e404f05ea85c543e2a6a4f0e658532c135648f10454830242d7a1e3b04e582aac29d61e4905388571460ae0a80b527c2004137a14ab0fb582c6cb61e584f0f2485824181226370540875643f7256912a2c5613e10020a710ae287ee43c7275a905405013e10024a9b1fb98cb5ceb1e1ccb0a5582c6c1336658f0f1a829c4611a0a810abd878e42d961fb92b588526c138a4334bac7c25ec611a4d92b2c7c20043c9216090540875643f7214a505e25463e3b9209b3056a8275414aa0c553147822a428e20b49295482aac399609cb04bd878ec6f020b72b147c2004137a09ab0ad5876ac399616cb04e5852ac3ed60b1b0a4d87b2c3a365b0f378898564a8b216830e4187564150216090f24827142b49470f8f24960a4da515b0f84de859e414f2628505ac9ebaac61f15b3370785f5411ca17650eb299a5c2c9e1fef0f8f824d43f3a17d30baa908d413e67b1b0f4985f9ca0a21cb2b707c2514cd2e1f95049a82cd4c86e7b1b39078b3743f3a6c0eb907dd03c2b4e09fb0fcb8db44ee5a6c0f8ace9095c2c9d740fad7b9103c81ee08eea207c2f242b661f55046a87554135209f30f8f8268c152675f7049f977dc2df615270f9382d5c158a1f0b0fae875a4c8b21fef2cfb8593cec6659d0aefbc5e5cee5a44e70b275d7de2b3a1ddd1b6887c2ce7821796acfbc7e74c15a772d15f79c76cf7b675db05cb85e5c38de1cfb0b7d95b6c124e1f2732d587fbab5ef15bd0ad985bf4110672373fbb8593c3f3a60ad3b969ef6c172e1cfb0a7d9fb9c81ee08ef046a8758c13e60ae305d1952c281ef7b0d374c5fdde3b9209bd2273824fc2b3a20c52a999c76c4dba36d105cb85e5c3f2e1cfb0b7d827ec2e0e1dc7049385a9c122e1f170bab82b1c3e4e0ae705ab85d9ca66e51b730ac857f417fa5db7047785de4a0ee1fb90fb5823ac29d63f730e6585b2c13960bd504d58306c3f76097b047d87eac17d60bbb0fbd8766c3c76) (ReplayFast.packedGroup 6 0x1d2b05559f37bdd8398c1053c6bb06137a09b3384987ccc2e6615530f2987df42c260b7304bd875ec2ef61ccb04e585f2c29561ecb37af62b062b0e1ce704f38572470c20a990a4c8291cdca609fb047389a73b98374d123af6730683121d8d0406ab603998314ad0f82907c3e9831d3b15d785ceba98309bd37e6904fc945a1ebd0b5e9342439961e5b361666306137a1f333d0f85ccb91835349389c623062eea17130ab66c306137a167504c685fd43fea67190fbe857f4a905bf418400826f42f6a1fb5043a87fdc185e0b9f0f6f8277c3bbe0c3f66a08313c8862164b0aa58275417aa308d0f1f9bc6c12f6177b0bf28732c2f961e5b051d82eac676a098d0e6f8208c2cba70c529f982b7b9a8329552218635063ca60b72faa0d822c1661b5418a8987df3aa83154b71206550610021dc90b8087c043c2209110adb851dc3cee1cd70aa582d843c620a2b0f158732c13961d3b53c0685079c82a64105fb8567c3bbe0c3f062787dbc16c240f6e720c2004137a0b990ee78563c16c27a3f20f0699075482098f0a6787bfc2ffe14df05b0ba906c6d2b040d520c552d6482084f05b0937d36483e2410abb82d857881e241de20a890616c23c5f0ea787d3c827dbc41840087724f07ef4410f58853dcff660b48fa20d59c57b028f80ea20c56cc16c64304f220fa8049725a441c2208300388830ad11077611062a9a1d4d0b8689633b0831d6f3e56827bbd083d581237fa5e059f0209cb7bc06c10652aabd817ec0641062a8a0b455020c26f4136609230a9182c8d7d01df81b5f0bf605ef0214ced7c0c31745b59cf818ed5893131f031ce57ec07de0629ca6e1edbc0c5ffc29ca40e8cbc0c51ec798a0a7ad3c0c53ac14f66e1ec3c0d1b44bcfdfb818ee494784c9a20a2b0f5e9acfc2d79cb818515824ac39961dcb049d943a327030c3f41c078e06137a097d72c085cfb070355ff0e6f7f60692a27c10dec0c52ac798a0aaacec0c2344b5c1ed818be8854635b03080104de82a043efa4f133066756063a7646710b9d79606137a09b30fff879f42afa1e230a918748c16460bb70b8782abc2abe17df04bf853fc15fe62ff5e008753c2b72e680df40c79bddd020aeecf40d54b4afc1ee81be56913ec1456162b0e6585b2cacb20beb193679a0617920945273182d0d04027b1b04e18232c2fca17e70ff38205c182e1cfb0b7d827ec3bf61fc70b938269c3d8e16270fab8291c178e1e5705938e185ee025671196292a643b1a0a2b0b15878ac399616cb04e582fad3e0215d50eb285d94393e161f5f809f1c416aa1d5504d482bbc2b525658df80f3c042d2a1e6ecf80c2004e09a58ad054073c06100265c525df7dc06179215b304ea82f54106a704d3396ae404126abd010f3782de48426c20104ca87a5415de09f304d482d8c2f0a29572a5c87864f1c61eb8de80c20052a020aef3b9587efcae5a17f50540876347da214caca80c2004d1ea0a810a658732c14566e98dc80c2004f8e2ca015f0082bbc2ef268f505408532c39960a2b0fb585cc42cf214910b2c820137c0308010ee482f243eaa51a904d4856a41152da0105408532c39960a2b0fb585cc42cf21491317176806b15a17517500c272c3c560b30e500c2f242b661e6f2109b080415de08d50eaa926ab84037cad267a608063dfe154b33566f006100209bd04d987ffc108a15b54800825f42afa09230a9182c8c12e615730a7f85514168a0aef0f379f2b4d55a44fb0540828ac3ea21ccb3df164007000215990be7830bc87598001ad7f85d142a8a0b453dff826cc3ae60b2f0f6f90eb2f7ff1dc904d99d7fc102a0c150b0a8773c2b3e086f0bb790bd4c1ea4fbebaffd67fcabff080104de87ed410ea5cc2acffd12fc83fe09d505ea820d4818a50eca0ffc2004137a43ad0ecc82e64c9860b43337fc51e48dff1f6b1e62853aab5ff1fff0b578757c3fbe43aca97fc7e749abd62ff8fff8292489fe1d5f0fef855fc29fe5fb2aa7fc26ac12f635aea27fd03fc2b3217cf061787cbc155e7e7ea87fc56cc2b3a20a0a07fd95fc165e1edf0b3f9fab29eff080104de9d5fcdafe0b8d0ec68272c181a0a0d0f6585cecd299637f8f5e85af429ba1cdd20095b5fe3b561e3b2eb65d5fe3cb65acf0aad595fe100209bd3e3f87ed410ea159f0eef82634c2ff1e5b399f8556afcff08e5393f579fe3d7a16bd0b1e996faecff1d3b0b9d8732c13960a3b0ebd9f72ad4ff1ecb160091db2e4ff73bf2b76828d483324c74be3fd6efc3b9e1d9f0f2f9a1fc106a0a352cb6937d4168668beb43fc23949d31487f8400826f4171a1d8d0eba855d41502160d0fbe53efe29960bcb0e6585f2c3cb608bb20e556efea57e164b2f8c52efe101a0a80b9dfd76fceb5246693a3a9ccfc15555dbf84ea8792c12960bd5051a95cfacb7f1e3d1626516fe93260c00bcdfc52ac15561ccb04e5825ec3c76308d2874506fe13560bab0e6585f2c1476177b184685af2cd7f1ebd3ad49b8caf57f161f0b678207cd3a273d11d2154afeb97e15b9225f82514fb455cbf85a182394c97e14af04a29e90ac97f08e525b4512fe105e17df2c5fc2514875968bf84009b9d42cf20a79373185aac3b961d5b0ec682e343c4263acab9fc26cc16e632d704bd8732ce8e96b3f8b6e878f4637d733f8e658272c1356097b32975f4fe2ac2086105405b4fe3b920b293de55d4fe13660b730b1e929628a7f1dc905e4874543d2a1cf904d482e4429d208a8a09fc532c3d961ccb04e5828ec3b561d7b2016598fe3dbe75dea31fc723ca3bd7a3f8400877243ed614eb0e758732c13961dcb04d5878ec2d565a4d241f9a0fc16921eb11baa5e0fe2aee094f366f5a0fee07e16bca41fc7af4e07f5a4d0aa58263cb861403f86008311c148e16470b7d827ec3bf616270f7d85f1ce9515bdf840b9fd8c71ad4bdf85838751c7ed953df8fc985e4c10c543df84de85ccc166640e90afe8724aebbf1e0f0597859fc16fe08ff2d26947243a7d49df8e938729c777d51df8400877243d6209b10e87855dc1292))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd9160c887ac413621e490a5582aac399609cb04bd878ec8595fd9184008772413661e110488874442c0209010498828ac2c561e2b04a28732c2d9609cb052d8536c12f6085b0fad853acf2a215cd056e82dcc2c7a08ad0b968298c3a19c1918400826f50a221d99043e9de64128a20ef0a758272c3c562f8d3c4875a4610021dc92fb8822a4157a175111e3828eb7523284d159787ebb35231ca306057aa463a2617c4d548c7ffda521ca9184de87ffc179a3f8d0ae674a4612c61d0d0f9678a462d7a0a3b0e6599e63052309b30515824ac39961dcb04bd824ecc6e1cc918ac18743319231dc904d9878f42c7a3ff8ca48d04fca109e491856e877cc1399c491e98882d84f47df891f188ac245b1230b615b8866246137a09b30f298554d11230b730b0987df361230b61578874247f78262750b9d822ec139617cb0ed582f2c9ebddf1184de9124c1365ef11adb1a2f035e2309454188a55057b02fb10db88c20043b921eb10e478263c169209456c887ec479f029781237f959c5ab0209cb6fc072c462a6e0bf77988c2d84128abf40e988c2d84128a1fb8f188c56dc3a1ecd110f7f60c4628ee1c8f7a2085ffbba23163705b0b1443da2309454aa06b44616c2463ee688c2d85aa218d118ee4826acf38a29d6ea88c2515e881951184d987af4479216bce288c25149be98511bad4925456381b91184a2bee03b22314ab0b5587aaca7321ccb0ee585f2c3a761ceb0f3d989d5dd81a1118fffa2f85942214fb0f7d857ec39f609fb0efd85c9c134e0b970f2b82c9d57c2164b1a00857fc3f6e088f0b578757c3fbe157f0a7fa2d8394230c0105e4856cc459a3045172e857246e7a26610ac38761c170e1cfb0b7d827ec124e08a70b738551c3e4e0ae70ad3aaf842e6aafe14008827cc3b16158b6ff0852742b121e890ec482e0413520ac50b128249439820b6d33af600462b660a0b0b05877b3bfc315b30ec58562c3d39afe18600856f42b660af50b7a85bf41702158975f082b14124a17930fb6827cc3b161c9cf5f0c30cca025abe1caf095dadd5c18be18586a8f84459a30450ae4974e519c1a3e18ade853ec17f62b7f0e7d85fec3f1a15870e738285c2d9216fd0f8e87e4c2bd995e1f0f0a0d8526c222cd0b7082f8429f645d91c8a873ecdaea5b530a3382c5ca7be0a4d057a9e2e3c3c30c015c708c11456fe15c913d1899847a0215870ec382e1c129a1cfb0b7d827ec2dea09270b738779c3e4e15a705c082ed42b1282e0f570c7ffc2bfe1fb7044785abc3abe1fdf0abf853fc17fec2e18aa5a2d8305c30bc90ad985cf589c209f30bc991b8c67a21e9cc670c30042b7a0b0d0b8685bf417021f931681713862b660c4b0bc587a7371c315bd0ad988b342dc2081106268213429f60afb0f7d857ec17f61cfb0b7d827ec3bf617fb0ac385c9c134e1ec70a8b8291c3cae0b27050b85b24ddc21d890562824942f261f9304f985bf411aa084b0bc58aa7316c3089979b0c25148862d361a09f8f17b26c3304515bf89e8c7a02238cc1b0c2044f1326b5f05118adfc4f4661492282735863a320b350f4c85264153238613e388211c188e0a470b238791c39f616fb04fd877ec2ff61d070ac38731c3f8e17270a3382d9c39ce09e70e8b8525c3e0e1ec70b138529c3dce1517044b87d5c3df61d270be38555df9421ec90ad088b34f9621dc95130824a42a521d0f0e478263c101e154b04a29a18b44c309450fffa31858f42d8610aff85abc3abe14ff21d6822fb18c308010ee485c043e021e110488856dc28ee1e770b9b85394fd95d8618400830042b7ab6a10e7e823f58f4287a1051785cfc2f3e1d3f055f852fc29ca555f05a18210c3f0616650562858942cb208c1222c8a77c170215c12d7071e862b3ef120c3d0c26f41366aba10abe825cc2ae68200d5d0c77241366fda1040a830543b9e175f26fa8537c168614e53aba7f6862b66173d775085ffc11fe0baf0ba6b468413e6378d0ab187f743d5a1ee332689478429460a2b3f988732c15a22e9b060d87eec11f63743191674686180217930e92823048b7e0b8104a885e8ce1524d9911377ba862a9614e53fd1998fd2f02b780db50c30042b7ad2a10b7e87e4c3a4a0925046085b642a061603056282e0416f20ae3326f87c84516dd2a18ade856cc2e461f230a7e8588c15c5fca18ade856cc2b121d8904649b94c158a178123a285894124a165904ec82b6439b2179304a2b7c843c461f230451876dc161e1caf04af82f7c3cfe16ff0e7e827fc3d72154b0ec28e39c2ddddf218ade856cc2dfa0b7904f987f4d2e421f614110b58832e4309bd04d9a04842ac6378d0fee85c74113a7c610f7682ae43eba1d4305a18f4057a421d7d05be829cc3ce614770e47a38837a4308010ee4a84850a42e9210440852043a521d0f04c782bdc3dee154b0a72a3f030a4308010ee4878443cee14e514ef7a487e242d1210597852bcf885f1218f6f8777d2701d12184d9a588412e6a040d090c537c29ca4de0c090c7ffc2bfe1fb7044785abc3abe1fdf0a7fa58831c431fff4b10a30842bfdd6218ba68ffa32c43080121d6a0885d4420abf0e3785395c88244592bf07a8863ffe0b0d110f825347a027c610ab782ffc3dde14e50568b9103044315bd0fff85c743e3a378d0525822fc2f06094cc610cde342e9a171d1ff47508618020ac7041385814180a1cc10bec7e0862b0e7bdb0e7d85f9cf635e821860082f242de209f104d482d54176a09a70ad3873ec13f614fb1bdf82e1c1702172117267bf073d020b30d7e0c57942fca1f8ec7e0c30e4fa260a78dbe0c772410aa2301061c878d42e2a741911df7ef075d82709352e0874ec3e661ccb0fb5bd7031783627552e07cf063b92147b0f3d8732c2f9614cb04d587aad9b821d48dee0c57943dca1fef0f8f964a4b61dcdc186049074c1151f5c184de859e414f20c0329c9a63034b8309bd04d99fb24b6c617330f998744c12261f7d0ec18594c89920b72d8e0ce90da38308010b1d878ec419a69d10b658272c837e) (ReplayFast.packedGroup 6 0x17650fa7873ec123e0a5d18a48731c2e4e1d930af8b3f430be308010ee4a49c43c2209110a8882f5c2bae09310515858ac399616cb060d82facfd9616d50aea87c143b721cf8cf78c30c4128a1f615338b9bc5f5e21de30e3b82a3d24e1e6f18a9b82fdd8de31edf061f957fbf5e308010ee482f2596e21eb10494874a4391e0a0f3ed19dbb4b3860b4304e182f0cf63615770bf387f9c102e0c17050b85f9414ba1cfb0b7d827ec3bf617fb18228561c128e1cc70fe385c9c134e1ce705cb8755c3d8e16270a5387d5c148e0bc70f2b82c9c29ce0bfb1c30975ad1fa21779219482bdc398a16f70bb2b6dc5f6e27b6b049a856556fa209a8fdb8c53dc162a6612edb8c7bdc66be6f630e8a9edab96e309b37338859cc28ee1dbf342182d0c13867b1b0bf387f9c102e0c17050b873ec2df609fb0efd85fec2b0e09470b938269c39ce0b970eab87b1c2c4e1f57052382f1c3cae0b270a7382fedace21f4f0bf28297470c231492eb5827bd1fa2091f0bb29ba655ce30a2b0f158732c139614cb4f80759c611ca6369345f799c6da7e9270d338c584429ae0b37053ba49c374e316457018769c6835a6fcd051a931d5a981ca718b588235c3fee168f0607a49c63ec258bef138cc114f635a2718bf28c11384e3f4710ef1871dc151e15af0faf828fc2efe0aff7198872fbe8e31dc904d9aa2c416860c233d8d8205c13f61e576fd887ca42c6e09f70ee78567c3cbe175f043985e7c3ec209450b3a991d4171a083530ec8556bbf6309bd04d9b9ec417c61fe30a5f87d842cea7aad18e882e33cf63abb10f2e87adc121e172f04ef825fc167eaeb12c5f6aec610021dc96ad88220429021d290e878203c3ec209453b769d9fcc7961e5b0aad8732c1396097b0f1d9f72beb6316bd0a6e8bd03ab6308010ee4b66c43c221d110b94856dd1a621736ecd8c26cd1362097354d8c5cfc3ec2e380c4d8c2515a362fd310e9f746c7ed6209650bf2b7ac439be0a2f0b2782d857b81deb1cd58b3ac4c196aeb1d518a68c39d6343ad33598563bed63aab10400826f53562eab10ecc82e643ec214790fb59ccfc29d59ab18fb0957fbd5631f6121d66aac639be1f9f060787cdc145e8cb155188f17d596209d505ea820d4de366f4f041e906fd7e61acb1e5c0a1e0416618cb185a2871bda6c2e030ea58f80c478be14cb0f658732c13960a3b0ebd8c234bcfd98b18fb09398bd1631f612d616a2c7de621cdf051785cfc2f3e1d3f0b9b8203c297eea314518602c615a21d30ff98c56443a61bf31f7e082003be630835221867cc6fa7e0800f798c26cc2b72d7314b98855cc3a1e8b30eb98c51dcda7d9731fe98b6cc417ee159f061fb24c43ec2e930ed98c7725566215295b186acc766621dcf4598c7d84128a5ac2d998f0cc43ec2c5112c5f78cc75462da315a1870cc613661e735b187f4c63c1e0b2f0f6f82dfda2625a4cd698c7e0416e1cd31b78d874c31a6308dd0b3a857342eb61f5b0e6585b2c12f6163b18469ed43726314bb2da7872eb3263308d36bf7a4c61002f13104de724c63cb63d2f1b587c4c63f6a087504c6744c614761e3b0e658272c29961d3b0aad928353462487ecf18c23742cea5b230b368c23470621ddadb18c25143ec27da2cb18ea8c534626eccd318c732c147676c4c318c776c107651bb1cb8768c6c6be0800cd18d9e4c1001ea319e2faa8c63d9677cd353f628c610020a2f04a2af0c413aa0bd5041a8c23465ae6f1b72186f0c797020b314e18c5cc411ba2f8d0b4887af4c026d690da18fd304c2fe7b0d6c18790c61662177b046885f2c15020bab2a96760c62cea51e105c6828d4f6a2b0c17c28828eb60636d7f2c7193dfb2063cdd104e4780c6d5beb910d018c555c13e5c031857887bc413121689372977f462be21d930e927bf463b6a5c391c3073f468b7e1d24c7e8d5dac126a74eadbe8c5a2410c9d7d18e569b5d32fa315870fc3873ec2ff617e7052b8315c9489dbd1860082f242b7a15b306098547cd4620b97062b873ec2ff614fb042387e1c459a38616ce8777462f5a82d0cee8c5fec17f622ccd6e8d8c147e65cdd1859a852d4136a38613e38946ec3c8e85d129b0929130ba315bd0ee187f0c2df9d9d184e48572415e21ef114247274781a25752c4e8c5c541151f1d18a67821743c9dd1d18f5a876d4b3323400d0e8dd344a5fdc1d18ffd8561c39ce09e7260077b462b6614fb0f7d873ec13f614970f2b9a9036da316fd0eb19ba832da315b30ec4bf3434da33861160fa7d442c6616b2dd68c237535a1dad18bf2b730335a31dc928f08fafcf0a20a2b0b158732c2d9609ab0fd5822a42ae2b850c168c232c9109fcd19e3185b2413e61d9574107b3462b6627a313318c11454ba303313308561c3b0e0b870e7d85bec13f61dc704938229c3e2e15a7054b85de478c609f30eca85e8c4606d420d068c2c547469c0d18fc892d4b01a35b5311668c1144f464504cfa8c2f242dca6948d7a8c7ffd7e821fdec7a8c72b4180208f53ab09902c2c99e7518edf879c416921cab0b6582f6c9a71db51a8f0820043ffe0a2b0f15a3544399609cb0b4f8532c29d61cbb0f61859e414f21d59142f82a04168a0a396ca8827bb1aa31fff0515878ac399609cb0a65853ac39761ec331427e54612f63c8d6fc876546179215bd0f7285f4c3aaac65105cb85e5c3f2e1cfb0b7d827ec108e0927045385f9c14ae752905738569c398a5113045c871942dfa1f8904c982bd4a055c6518adeb91441566511304c98595c3cae16fb04fd8529c3a4e08170e6285bf411721464d128c20043b92097b0ebd85dec399609cb0be5828ac3d960bab05988be342e627ae10454791465f224ae1287f711463a8a31cd78287e14639961edadc28c5c54dac5d851bad4ac10330a315b305138295c88d5c851861c827445425f051ac5482ac439620c0105e487e4410a2298105c07fe462d5a31cd1aae77e4610021dc90abd875ec2ef616cb04e585f2c14d61ecb05d5822a418121e491fb1829c42da20a80cdc8c20043b92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20710b0e82b44bde1ec6984de826cdaf5217e30ff185a3c11be1c7f483487724a10a14cb056587b2c399616cb04e5828ec10761dab26f6822a42dba56c4c834c7d3c2fca165d6944876fdff533c5f53188532bbf5308010a5e8b13414121de90aa487704aebdb7a9851d8b6bbaf530b611e2f8532c39960a3b71d4b6ea42fca8588edd4faea42e1e413ef5d4f4ea4827e0bb70aaf8753d88121ebee9d4ddb143f7e413ef1d4c59754481a3a98a6582b2c3d961ccb0b658272c2eb61cdb0ed5944348ca18da98b2ebc743eb530bed05cea66a43fca1e370afb82f3c173e165f0aaf8237d949199a9ea1482114136a0ab505a285515f0420c017554856042c2214d704eb824dc166e09b705db829dc2fae1dd770188568416c20ba11e2f82b5c6b5a14cb69448c234399614b7051d9f72bd5530c0105e4a72a42d620bb10bd88235c3eee1df70ffb8543c2e1e168f5ac485b251a519ca984008772543a2a1494694ac2a5de521e11048885444120216290e6b82f5c2e6208e505158732c2e560c1b1180872247585b0a98400877243d6209b10abb82bdc11ca1e4905558272c3c566e98f794c7724137a09b34494936cc12ba155d059787b7c2cfe0b7f04a7853bc14de0aa304728a13414561e2b04958732c13961dcb060d874ec29d641b9049d87df4157a3aef0b418520c13aa08f90442634a610020b6105d085984189e158f0abb8735c171e178f05408532c15a21ccb0515bfcc392530b617018624a7c2520c4f0ac787d3c3a9eec88f094c2004137a1fff0472a30a5cc52c6290ebe85ef438fa09ef0eb7b610575221e2b04e5885b3cc5309bd04bea41038c53080104de87ffd8b921fb50a3a87ef414fa1f6f0a378a1342b22162b0f158d13c2d9609cb184e87d6c29d61cbb378d877343d8614f90b3c630a6399e47e1131d8a133a853080104deaff2439021d990b6b8275c16ee1f770ee782cbc295e09af043eb6b442b1e08e504a282d84a8b21ccb04bd8c2358321bfc9ebe4854dc166e0bf70ffb8567db5a20c4f0472bcc43af9308010ee4b192412ca1ee50bf28579527921eb104d8854a43a521d0f0e47855dc16c276df0f2464f277a92a14904de826cd6b9216730a3b829dc2d1e17bd0e3e8247de99209456da86d7270592f1c97ce4ae7243a9ec5c984a2a4a248861f9c98adbbf643739389c904de826cdd39309230e9182515231189c984a2baa23e3931dc904d9825742aba1d5d0b5b859fc3f66147304a78307c293e094555c482af413aa0bd504de87ffde5921f7940248732c14561f6b0b5d85cc416625b0f0b489564413fa1ea2f964c29bc48be4db31426856441546c441157760b262f5ac4c904a78307c3ce20b4905558272c3c765a4cfa64c26f413660be30ff187d3dcea2091ee264c26f41366eb49486482f8c10261f4f048f876fc11ba1e71335f82f5497d990c9f7a487afc3c9e089f040fb7d24128ad850efa4c27555912308cf7a4c2375769209bd6da482ef428fa1d4f0e4f9e3643ce266bf05a4828d4e989bb49bd5fabf03b693928904a2aeb43d69308010ee4878443a2215b70a3b8735c3fae0c37045b879c411ba66c54ea46f52722920b610e6b67526137a09b30f5e9d9fc1476163b0e6585b2c3db6097b047d87d6c17b63b8d05e6a23043cda1df30fbe82dcc14aa0a630fa9922e3a2935d7516d6645278292858950a4f7444109dc14985b08253b02931dc904d985b74fe21de498ee4828ec2a761ccb0be585cac13562f630bcda122439d21ed10f8471927f0428a490b088535c126e09b705db829dd9493d3612ca8629263b92c2490b58854a43a52dcc15124eb4442aedc24984de826cd109216730f39851dc2d1e17bd0e3eb73043e9e08e504a282d843ffe51e10515878ac399609cb0a6582aac29d61cbb0f6197b8b1093c3890b5b8543db982094f04a282d8557125a4cc024c2004137a1fff0a6585bac29b609bb0abca6e242c5616cb0fad87aed95221691054082344d1ea08ad3aaf85cb33713080151c482cc357130801051d824ec583a1ccb0ee58532c1256a389cec085cc38713b98946c4a762411ae170f66c467627b9821cd70ea7b3627ab125950c6c4c77ddb982084edac4f80c439edd5898ad0be625b9821cd70427a16261742246efcc4ce8f43aedb9898472826f41366dd1150c48248c3a4615b704a282d85231376ad3728877234313094505b0b3a23031309d505ea8c23465ae6f1b0bbd8c6357e61ce89840087725d5121e110488824c41456092b0e658772c12f6093b18469ed453721ea89c944b614355131ddb05ed8732c2d96163b2a7f74a262f5a3f96c944c792c129609d505ea828d4de367ad0de44ce7b46002a440ce44f09c55111ec89dd3882e3b5913080104bd875edf2a21ccb04e5851c4295617ab0f6591c3b09131dc91d89b214513a1d889852a82dcb3113176550687a2263af69930d444c26cc2b72e08904b9855cc2b6e1d0f54d8782263b9209b3508487f94182a16150b1b824dc13ee1df70ee78567c14be175f0faf85e7c10be1f610400825158a2262ff05a18270cf636084f5e0085f9c3fce0817060b8285c2fca0a5d0e7d85bec13f61dfb0bfd8c1142b0e09470b938269c39ce0b970eab87b1c2c4e1f57052382f1c3cae0b270a7382fec70c25d6b47e885dbc17de68f50bb29c134b2da0a80d084eb8243cba1eb7048785cbc13be1f7f710482cfb5c13080104deaa8243b320b990b6b82ddc165e09af051787d84128ae8b13d2182d0c106a66fed504f08243c6e15f705cf8597c11be1f9f7104dbb344f5e9a30e104f29c508121cdf0e5f87cdc127e1d3f0b9b8203c297e59510ad082d842c9e17e5052eb1027c4e253f2c204c20043b929ef10422826d4116a0ab505a2855143ec2bbf10a4087ac4125214d70e4782a3c141e59c33ed1855dc16860bc33d8d829742fce31490e7d8731c2e4e45bf6fe885bdc2ecafb70ddf8e6fc42a6ec6f0cdf8c26cd0be21de30b39851dc14ee1dbf04f7875bdb0827da3227d82d0c17867b1b5738b59c42fce) (ReplayFast.packedGroup 6 0x9452c31610e63b9209bd05098584dbeb21f7d0ae78760c128ad9112f9ca80e43a9233550e5e680e7b22277295fec82d23ffb30a3b0f5e6ff663f2a1fb14dec85193dfb31dc9313a87d0c1676173b045d85b2c139617cb043d876ac179616d3045489d8c83a59bd9abc985493d7b3bdd955ecf256527b2d3d904e5876ac6b5dd3d98b9da456327b3097b0ebd8732c1396147b0b9db85637bb395d96eecc7b3de9828d59313a8532c3d966a930e658272d6f5195d984a2aa7642c5e6ecd4b1885684125eb8590e9787675adb1a9d9db6cb3b65fdb20c5d0bce824bc3a5e1e130a6e820f484664f52ff6ce5b64142648790f09874bd75b2092ee76cf4b643a5e179d6b6c6db662b42e840eb6ce1b652db34f5304e5876ac3c762daec36cc284df0b2bad98af8854942e4e1f270e7d85bec108e1d871c30a2663a5b309b30f29820f416e6097b0e65828ec2d79bcd9a09fa3563b9b3ac590bd7673662d96149af66cfbd642c96154b5a6cbad642c5db4d98400877243ffe9759446cb46643d621db10bfb8243c161e088f04c7a78c5541188d98fffad564117db0d984de826cdbe221d5304a987df416e60add0f8aa6a43beb309bd6aac826cbdeb3b75976aca6d651eb3eb594bacb46636eb31fff53ac8223b2eb31fff5b2c87edb4eb3ed5975aca6d654b32b65904c7b466336b314e565ac7ad663dae177768cc72d6610021dc972ac878441222d658c9acc5d6c3b99e3598e9d85cec399609cb051d875ecc395dd598ece8b9751331ed598b9b8203de6c1cd59846eb15631ab309451e2fba1036ab3a599055f755663aa609534448795663ec27388d2acc317501a1c5598f5e828ec3c761ccb04e5874ec14f6627564607256614761e3b0e658272c3a769159853db8566c4ea1732d0acc25ec3af61ccb04e5851ec2e76ae59313a91c4b5cb309bd0b9dad5049ea5f6598a72b59636cb3a5990f3b75966128a1d310515878ac12561ccb04e58772c3a76097b053d93d4c12766275792ce54442e65b259841e91dc42d7a6275051d878ec399609cb04bd829ec9ea698910b996b1663c66d0590acc87b5c2eee17cf061787cbc155e1daf422cc22659491f859c6cc824bb70b3b031582cba22330b3413f5e8c7a166117a0a3b2fd68732c29969a30d82cd09653461d059844ca966320b31cfb0b7d8211c3b0e8998c02cc269c2b4e1cfb04fd8211c170e8998d7ccc7ffd4b321fb7044785abc3fbe083f0fffb2e642e9e17e56dccb8824117ddb99d6e8a1744142e9dd1182272e672922fd98c5ccc5f9c102e0a170e7d827ec2ff60887052382fed88a1fd99847282515d481dd998fffb36642b7ded99cf9898bfb5b339271045f73666128a8d99d5188f17de332acb0eaccd13142b7995998bf3899747aa1a5998465b86642f6a1d370bfb820bc3b3e15df0bef858fd949189999bbf82f23e3330835051aa0623a333413f4d18b69c3c33315bd0ad9aac6415fa1e230b9187c8c11460af30b79876dc2f6e0b0f0f87872bc12be0bdf0f3f85bfc29fa1cfd0fb9a7264156a1f3505f285f942bca0b4f6e4c87cfc10460ae30e4b85beda842096f0b22b24a3b9330a8d624c6726759320823758c6b2675132e49905a78597414ba1f3f7198826fbc93384990f9fb12662ec28898c24cc2e7410ba087f04dfb60655462b918d44cfc26532320b4ec44cd8bfc3e7df0998524b5c65a51209bf478c82b8c292e0a970e7d827ec29f608470acb82e1c3f2ea6d0c78cc2114168ad4b104b775c662b428719042282d15c062096ec38cc2b8c292e1cfb0a7d88b35d63392710f9f6ac6739120a8d0411b74643cba1eb7048785cbc14be09df04bf87dfd9491bd199e2f94783ba3315bd0ad9af0643bc60c130e79871dc2cee0a8f0f47856bc3ebe0a3f0bbf82bfd5231b919847289d8cd3899919b045904fda431a919b045904fcdf9aaa89690c8233c2fca165d3518b6f44172e0c570e7d85fec29f608470fc388b35043238614fa885724139235d3053f87a7c3f621ff105df820f4ed8a08dd051da230439966fa90feda5da3a433508514aa94784748617d568e0608662fca22cd15f76f06610021dc97ad4bafa4110214810b5887ac413621db10a94874a429ae15f70e878723d2032160eec0cc26cc29560aab0e658272c12f61e3b1846b4067eb621ebcc80cc20f4edbedfe97df4825942fca15490abb77fa6137a08dd3b62828ec2c761ccb0b6587f6c3a760bdb048e878742cda158361f47efa6141e085d13fa9fd2d4491ebe98400877253bd21e11048882ca42e5215b70a3ba0fa4396dc3e98bba87df307d309450e98828ac7a5e8290cef4e17a4165e1edf04a2969341476093b0e658772c2996092b1e2fa6e230bd3e1e90ff2824dc3bee1dcf0acf8317dba22084f0bf285974c4aaffa96288787a6100209bd417487664173209d70fbb82f3c295e09af043e859f42a5ea2e90ad082d842b1e17e50b2e8251555d21fff2621821e572621ec2d574c5d943aca16cf04e7a5f459ba2903160188572345d309456f989e90b05d309bd04d9bb5a54ed2ace904beba72359d30945527482e7c11be67e0da74e8945ea82608b1846a70c349d390e946d4ba3a414ee168f0edfb77443e9de8e9c474bc3a4166e67e0c474c7fdccfc1f0e9b3f08313dbba20adec874f03a438fe64d13b62703a6100209bd5bb4821d428ea1c750580829f42dbebf41041a8fe236ed3aa313045a6e232ed31e0d0a69874734ed3dd6904a2826f41366eb6904918748d2311eb6984de826cc11caea410bf187f8c38fe63694dc499344145656c50e6585b74bb05dd6984a2823957e81ed698ad0b95a35ad31c710aa4735a610020bc10b2487fb4150208410b36795a6100209bd763487ed410ea14750e3a82cdc3fee0b9f0eef830fc3f7a0a7d0b6fa59a4189e17e50b2eb4a2415be308918468a7c412f6157b059a852d4136a1ccb0b65a18c32cd3083d20dfa49a439960a3b0b5e852f46b5e1e4b04ea8e0142af60a090e6885b2c14d63f62c934c26cc3ffe14db0fed826ec2e5a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16fd0bab8de335a8b1dc904d9b211412ca17e50b72b45151c8a0815060a8585429be176f058f8552c11320a450568878d44602688504cd745163b9209b304ae855742d6e1e0f059787b7c11fe09450a778552c1132305ec722c2264137a09b35222b891412fa157d0a918743c15de1c9f052282b4471020c1b050d8732c2d960a2b05658f17c1661e24584de826cdf70a1d7d05be85f8c10261c8f0bff827bc2d3e154b061c8215572221ea540dc8f17b488b08010ee4878441222151105eb830dc46020a451a2f721162b7a27a3402c89985bab226634d5c82ed5d9a2094d0ac38761c15ea1cfb0b7d85bf43b8e16a70b738245c158e08270bbc9ec4de80a09430f4e7ee1612ca17e50b72b8e142a9609d505ea828d43c7e0baf04c79bc6d30b1e3858400826f5fd0a08750a3a85df417ee17ef0fb785c7c148a0ad1061c821545ec639dd6f248732c1456099b0e988ec4c13221f15464885cb439b60adb0b6d85b2c139617cb0ad5855ec1156091b1c367fa17bd0a0af75dfc77a1610021dc94b4282204136215b10f7b8c18c15a22a62cb42f2924100209bd0bcc87e64139e0ad1694288c0429d2161b04e5822ac39361f09183174a1610020bc904de856f4e982094d057a85bf5410a1cfb050385c1c108e16e70fe8826a4134216f104a1945842d3a1d870eb685bec2a8e08e90a48b82142f3209cf04a282b443a62260f118078216188a28c2d042c2f242b0e51610b789178c7aaddf05cdfca3c159e0a1de53eaf73c17820aab04c782c56cc3e6a09350ecaad8144cc2dd5904f987a242b0e153d0e7d85c1c168eed80d582c2f242b7a15b35082ac41429521e896c8285bd413e2e7f928b0873ec170e17870b8382d1c3e2e0a5704fd877ec2fa23401054b8599c40a2094d04f982c3458d5d905860082e0429f61efb0e7d827ecf9323d56d882c3005c372de05420282e03420ba27143fc704162dca1d89455cbb3453571de058a7d8adfc39f617e50b728561d4c0a5160db02c2f243e6a1595172e826a34c0b0c0105e4a1fe5080a0b813729853ec15f61efb2da9873ec2df609fb0e6387f1c28ce1ce70f638545c178e1e57055c85de459e617697a0282bd447c1f4058ade856cc2dfa17d90586830142f4697f8c202c2f242b7a15b30b7ab9fe439f608470b638771c122e0a5704d482ae42ef2340105289c9043db216fd058689df4129a25010e3385bec104ed4211291a5fe63ec66940f3fcc56f428ce4a8160e861fe62fce3b2f64fc6efe6159ebcd90af766fe618020bc9041185f0c7a0217e7040b8285d2b321cfb04fd85fec3e6a15870fe38519c39ce0997052382f1c17f6177905c085bd413e251610f44826a414a2160512918538c10a6164d0f8e857b393f30c010bf38305c142e1cfb0efd85fec3ff6158704a38739c13ce09970a7382fec82c20b80e77cc27c43db2516160e88761c39f616fb0b8382d1c2d8e1dc705138209c749a1eb9353083014163a1e850a8c6cbe6180215bd057a85bd42dfa0b810eb182bedbda216fb0fe9854f43eae0a4ae67cea3e531f294f9118f85f94a94194f98ade85534129a0af55dbc85bf43eaa1dd126b0663e72b321f3520606a3e6179215b30be18f4042fce1fe7040ba566439f616fb04fd87cd43a0e15870e6387f1c2e8e0a470f2b945842fb216f104a8826a43c0a1dd1102892903f6f31caf513c6ede6179215bd0ad9a95e439f61d070ac38731c3f8e51616eac85f642de21f3504d48254481820c470f23878142dfa16fb0bfd87d8c2f4614b90a8b8555cd281a57985e4856f4108e0a270b738779c2fce0917052b826a42dfa34010aca8758c2972f5b962709908382f3de793045a9664175efbb8ef3cc7d95f8f2b7b90f9a85b954cf21cfb0ac394585e4f268f104d5699e618020bc90a7d8211c2fce0a570bab82e04135216f50528a5ee3e4f31ff1613c6c9e63ffe0bff0bf28b4cd5f31a279de6caf1e384f3dc794e3cbf1e6395ef360de3ce966413fddc798ad7bcd8338f308010ee482f24137a1fff65248766417321f990b578273c2b7209455bdc87cd42fca4c43043c82d0ca942afb90454856a4135208470523873ec13f61ffb0ac38251c39ce09e704cbb76e35f731cd1062a85a945efa3f62dbdccc1147a026800cbdccf404680272413400854d48881fbb984a2a616377730c010ade8294417020afb05fd85bec2ff61ee7050b8f4042dfa355d3ee08758cf8c20bf90571776e618021efb04738205c17023d0120b07d6e6179215bd0ad98211c144e16e70ef385f9c122e0a5704d485bf4680209f30aca852e42f4664210571854d45f81e1b98b78827c4dca5c1b98622adf0303739cd905657fae618020bc90ade856243d120b8104d485bd413e2179104e0877641606160313a3857b30d730b810f9c8defc4882c2b8cd5cc8c7d2b323d01106e72ae74b320976c55cc998c68020c010f2b911c413f61f411d3270ae7b9720b3504e47f2e63e2a0b72de5ccf17def01dcb9a4ef8fe141391ecb9da5c826f359733c5f0a7585cecc4ea6284da5cc53ac3e36173b0fbe82d65d5221ca5043c7e2e62e760a7b313a874cb3173c8b90aa5b73635173c9590b5e722e7e17214e56e6c7c2e7b9b209b37b1cb14e43b66abd95f9c8763c13caddd8df9cc25158672f3395d9c89d8c29961ecb0e658272c28f61d7b0f99b7c45beb21ecf05728573b767309bd77889694c3d9e1f7d05728754c2b9df3398e9d822ec399617cb05e589d8c83c5c339b13a87d0c3a760b3b045d8732c2d9617cb0a55821ec179627636848875242da60c0977ec714e61366d93964aca4f64a121d939e49c8763c128a413f771c724e6136609e50b7287b3c2b9e095305b9825ec3af61ccb04e5851ec2e76627530897b8e6137af4c113b1989d53471f63984debaf643b1eabd90529b28e5e982627504a2904fc4ec69a39f7889c64cb4a61f7ce51cc26cc3b66d23905f9a5b63a47309bd7fec8732c299609ab0e9d87eec12f62763313abbc455d821ecf421c87ccc2cf6f3c10ee585b4c39d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcb0be58532c3a56156b0b8d878ec3ab61eab4d1887af48cd20b8d0ec685b7412ea0a810bb887884e1061c790eea85914e2198495f7ac8783d9e2a5a4cec4ae4255912998958be787cbc3b5eeb58e44ac7ffc2bfe088f0eaf855fd1eb19095f38aa9c554b3214df758a602562f9e1d5f52cc8537bbe2b0c010fff8760595720876e78ac28ec399614cb0e9da68c4e4119715852eac9e3ce2ba599047f69c574b3217fee38ae96643dfd8715e9b0ad3a3f62baf996ecc6ec5639ce9059057366c56142e3d00f58ac56e5d9b1ab1584f2857c42b918b158ac385e1c39f61dfb0a7d85f9c2cce3d017fc860c5613660b730f299d4fbba2b170971486745612f6177b0e6585f2c14760bab1b98975c3aa2b3e410be6654575a620800f28ad822d0161a5158af385c5c152e78790562a9855342999158af89bb84126aa110e48ac2f242b660bb5046a87d5413e6ded104d485e8cc532d59914766f8562d2aa110ef0ac57c59ac19e15b089851ec38f61ccb0b658226c3a76097b0fbdac3641349a6158ade85cf43f261525049285c0c99219a158ade85bf42b66260b04f96285614ae265d1d686c8576fca16ad1e8085f9c102e0a1745cc873ec13f617fb0ffd8741c110e15870e638519c39ce0a4705fd82ac5fd7251610b78827c43aa1b81584d9828ec2c761e3b0e6585b2c13961d3b04bd87dec16e6b0d90489be2e3802bb7e50f11876dc161e095f05ef879fc2dfe08997dbc8552d78f1b7e5a510b8695234ab3a56d68b6794128a089951f2830c5dbca98e568a287dbc15de09ef0bb782b3c2bde0af76c7268f96120a0c31172fba795a28aede56fa2b1793dbcb08010ee487844122215110feb8575c3a620b150f2c8bc738bcbcae50b728c11503ca9360ecf2c53942eca1d1ef4f2c26f413660be30409875bc123e98890ac882b442e3634410e98607973dcadee50a7ba8b93bdcba6e519b167b96100209bd0fda821d428ea1c7505fb829f43c7e154b1bc269b96100209bd0ecc85e642d9e0ad10ac882c545e3a1d30e572ce57c9ed682e519afa8b9569ca8ce519b168b96399e146f106160b9612ca335f56728733c28ded8e505b76b39769ca84e54672c5fbd29ca171eda72c5b3c139e94e5856885644162a0855669861397b1ca2bd3102b8267bb1cb154b79b0663962b7a09052a50bde9412ca15350f9a85b9590caa1051aaeaa9942f0216f504f88253417ea0b0d0b7ebe99439f617070b638771c144e1eb905bc9a9842b0a9851063187d8c16a20bd10af982e4c3d1251610ec385bec15ce1e170ef687c0c3eba1659044c820043b92d0a552b287844165215b70a3b87f5c186e24ef0aeb69597be8ac9a504de826cd82cae96504beab993d2cbf1656f328552c175e34def8b2c2004137a1475061f8ee7c70822b30e0b2c200411021d0f12bf85bdbbccb09bd04d9ad9955ccb157d04918587c85621c9edb32c26f5ccca0b7d1b5f799970cca16cf1c778273b0ccbbcd91a6f7e9963ff6158704a38739c13ce4860d532c30042b7a0b810a7d82bec3df61cfb0b7d827ec398e16170f8387b1c2c4e1ee705e38795c2bb20b7952328253415ea16fd0eb19f18348cb15bd0ad982c342f1a16fd3c3087d8c16c66c010f8172196180216810b8685624129ad3a50bf387f9cb7be1cfb0b7d8758c16c615870f738765c14662cdf28b07de96180215bd1822a4d85bab257a10ac385a042e1a15890e7d82535a74a0af5049a85bf43ac67ca8d9d2c7ad44cc5d3a585e4856f5b5a254a104a682bd42dfa1d630a5ca96942a6a4d61201f957643ba21cfb04d48561c2de25160d2d2f7564dd420b870e7d827ec9ec26aa90eee85bc497bdc9a58a7b8733c3ade146f0f37b2923234b1f797352786962b7a1db50b5a87a6470c2304513d1a4d84108e2a5d2bd0873ec2e1a158904a682bd56da1e6a5e35285ab593a1c6a58600a5d15be0a09055bdc825943d6a15350f9a85f942dcaa1052a508d575a64a0b810a7d82bec3df61cfb0b7d827ec2b0e09470e6387f1c16ce1ce70b0b8525c3aae1f070ba387b1c2c4e1ee70fab8291c178e1e57044cb42950e4a16374692742963b9209b304ae855742d6e1e0f059787b7c2cfe0b7f047f82514183e149f0aa582af414761e3b0e658272c2996acb8c392c20043b928d250b8087c043c2209110adb851dd2eb2154b6b2c74c96179215bd0b7a827c5cff2094d0e7d82c354cf216fd0a5487a243b46cef8c692c20043b920bc90ade82515be8a9825044085204136215b10e878723c131e1ef70b7b8552dd44a1e890fa49f70413520bd104a682bd42dfabbb90eb1823a43f0aded10fae820e46f1a1fdd055e828ec2c761ccb0b658226c3a76097b0fbdac3642b49ea2584de856f42b66516170dc9e70417ea0b0d3bc085bf4f0c2720105a887bf43b460b0305b18546413e61fdd0af987c2c3eba0abd051d8732c11361d3b23c987df4127215a4cc12ec0942a961eff0bff878fc175eca48d812c2004137a15bd0ad9b97143f6a08750a3a8777c187eaf513bc082d4439a20a3171e294585c372b2f93ce0881442a320b0d04f9b7b44163a16fd0af982e4c18c616ed159887d743996175b0ae678f163b920bc90f4487d24fb8209a904a6856a415ea08a90becaeee413561e050e658528d26b1e5c585e4856f58d8a1e890fa49f7041352094d053a82bd42dfabbb90eb1823a5bda21f5d1bc687f74157a0a3b0b1d824ec399616cb0ee58532c13561f5b04958fe7dcd8a3c5f5f9879b16135ec1790b6771b16100209bd0ade856cca2c21fb10b78b86e47aae14e93ce082c342dfa786139008768c16061e8505b1859642a3209f30fee87c2c3eba0abd051d858ec3c76093b0e6585b2c13961dcb0a6585cac1136097b0b8d853ac12563c9f0f849e66417321f990a57826bc2d9e09cf05d788efc1789df4584fb8773c2b3e14df62888552c78be2bed1eb38532b2e8b0c010ade856cc2b8216810b868562599f298f956a287cd4396a09350ecaad8144f4626616eac827cc129a15870a9e82bd439f6) (ReplayFast.packedGroup 6 0x7e590e6f92d258bea0adf1d21828ec2c761e3b0e6585b2c1396097b0fad825157e820b610627831754bea16df7abaa55d43e2a1f33059985ee58ae9a5f585f6adf938beb0b13046e8b743f3eba4f558faa27d5f9ea0a2f04a287d84f88589f58407bc7d6128a98b0d8fac72b4b842eef540fabf3d5b1221576c0fac2004137a1d9905ccb12442b1deef58400826f55f0282f5657a876643f320b770a97878bdd112637f04e5828ec3e360a7b0e65825ed0869caf584d9bf3d42c1e0a0f50ac82c4c9ea609cb0f1db406305eb179d5e447f3d6128ab17546ac8532c3d960bcb0e658272c2f960a3b0ebd822ecc4eaf174d27afbdd55eaa080104de87664173217990fcc82ddc3c021d01043e859f496924c433045a9cd5e0ea152f0f1782675326a9f758524b0053deeb080104deabd543b320b9905bb828bc988616c34faa69dd63b9209bd04d9855743aba0b2f0f6f9693592b20a3b0f1d8732c139614db0e9d93d4c3a261f7d41bac560c3d060b2cdebac2205baeb174d57aa675d62e9a08010ee485c042e52af54fabac26cc16e61e531460655d7c92209b2f2bac56846769a575b5e8b5f438aeb0b533059615d613661f330b998244c4b7d997584de826cc2afa09230e91a59d3e2ebf2590f996c5d628f620bf4bc0645d63d6a1f352e1caf9d5a2926d7511666f9d67a027f390bf38285c39f617fb0ac38251c28ce0bfb47a8659d6113209450ee4a462547523c5efd3afc9d42b321ed70bbb85f3c185e1f2f0ed7a2d83e4eb1fff713a8223c2afe9474f13ac5395b8e9a2758e9b85fdc105e1d9f0b1fb0b83b8ebe715743aae1d52eb2a71552cc8263c3c7e8458ea3ae9664131d94758fff857fc3f6e16af0eaf87f7d16c1b8758fffa0253b0ebf0750f17661d74b321e3ef43ac7ffc2b3216af52cc82ebbe0eb080104de87ffc390215990ecc82e642f3216d704eb87ddc179e082f0b97872bc2d5e15af0f008740410fa167d539a854bc11ba1ebd051d858ec2a761ccb0b6585f2c2e5609ab044d8296c29b61edb04dd87eec12f608fb0e9587eac17d6171b0fad82f6c3d761f7b0bcd8ee3429ca1dc904d9a7f55a622158f755a82dcd1d6a1dd5056a821e42c7ac1b504a9824cc29121e6d05d4a3443836b1dc90f528262c29128d110fd4822543a62092d654863ad63b9209b30fff825143c6a73390545822a4166609910e7c871a43d46e734f55ac7724136615b30fff876cc2be61e133b2982ccc3e6654830536879b4399e0a530b6982d0c145e1d0d0bcebdcd42f8a60110b6782dc4294608cd0b4a827942f921f09183185a94159e09630fca87b54165a1fb90fee856857e6a8a151a009f38413e5bf358ad9876d470c21e472a0985fec16c6a030fb9ac77543e2a1c954a8a87ee3ce6b1c6d0be669cd6bae29d157444828ec2c76153b04e58732c2d9617cb0595822ac3e361c9b062d8276c2fb60c3b0bdd826ac18361e9b0a6d826ec3f560beb054d87d6c3d761f7b0bcda80d411ba14e5581aba0d5086ae9354c9af4c442b1de9358524877241366ca3505998784c16e60c3d04a2b18d59c6a086d048e85c2439d217c90e98856441529ce358ee4a58d411520a950ac8896bb2c6b1fff04c8822548b81c6358ee4878d4e67208a90b8482644123a146d0e34728d613661e53049982dcc3b9209453bccb50d43c6a6011761a85f24132280b10aaa7b0d63b9208a94a8a87ba42ada1ecd0e98750d615aa1c954a8a879b4103a8d10c21ac26cc16260b330be28794df971e83584d982d4c16661ea50f09b6223606b09b30f9985ccc3c268d40d01ac78bc135aef550ac7853954faa9fd5842282d142a8a1ccf05678564439f21d31056a85344ee71a7d58ee4826cd3eaa0b430b61828bc3eea0c5d04a29de642b42d8d5041ea1b542d9e15f104f289e8dfdaa1e350fcaa05256baae291059990f7c15d21df36a8a6d75613661e5305a9824cc16e609cf3b298733c2d2ab1d51c308211c39f61587456082624a2c1b1d5d58a8561c170e1cfb04fd8295c2b4e79c8ff6ac26cc15aae6d50f2982dcc15ba1ff30e4a85f351a220a31050eb3303cdab09b3059985fcc87bd86d58600826cc2d8aa4d504e785b944f468cd5056a87c542e2a0b73418aa344429161e630ff885874159e211f05fa87554129a16f5435c633563b920bc50be285dc4126617c96e8a6935613660b53059987a941226d888ec6af47449e0a15e304f18528dbeaa1ccf0bd1a95643b46d4410b7282794159e09cf60dc85b3bbeab15910b7c67d56128a0878f7aac7395a621af55fccaadd543dae177745b06dd563ffea7550fdb8223d16c1a755fdaa8584429ae8b60fdaac56e5d62ad35559caa2d842d6215f70bfb8243c161ee354e9aac71dc151e8b60f1aaece5506aa14e5592c60d5610021dc9617087ac4136215b10a808583c29cacd59050782675b2aa0b450aa2853dc15ee15910568b5963b2ab9b9504a2b8d64edbe62750aa4855dde8aadc550ad09fce4459a0be10a7d82bec3df615fb0e7d85bec13f61dfb0ac38731c3f8e09a70eab8529c148e1e5705938e18468029915582a85bdc15a2fb71057bbbe552da2c915216587bdc3a2a1d7b49ec8272c3aa6ecb8ee2aece94608ab0551e8082b4530aa0af6fa2ac5b9413ca1ef70b7b9844d3c2a147b052a8732d702a097b216566157c34ac0152a50827942be2be157bd26c157acb215910a7bbbe543d7a42cb056682ded472a1dcb0af5855e3df2b0a3b0f1db2564399609cb04bd93d4dbeb2df110f7b85bdc2dca15f10b4ab785542219b95c58a9db7c2a9215770f4c87f850b29b3958400877243c2209117b2c68e56137a16bd2165858f42af693d90b658286c2cb61cdb0add821ed8b2a1f2d0f4185b4c4602aa90e2caf324413798595d58aac853f32b1dc90546b2654165217290a3bbac53932b1dc904d9a6255b12a14e50b61b7a54102a0c150baf87d84128a7574ef4ac2004137a09b3424a82f8c3fc608130b398723c2f7a1c7d20749520cfdb2147b0e3d829ec2cf61e7b0e6585b2c1396))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf994c336c5ed42bbe17df513ab533334db1dc904d9a71b4102a0c150b1b827dc3b9e159f0f2f85d7df8da08995e367f1b629cad4ccde36f53342a96988cce36c26f41366d4cd0f19a3ab5ef5a1e7d04be855f4124615230591825cc2b6e1d0f05de85ecc3a9e822d0f8c87394108a0b450aa2879bc16c247e37fd682d0d4281ffaddaa6b53342a964839391c94f8c3996326d21717deb63b9209b36a668552d875a095d0aae85adc3c1e0b2f0f6f82dfc129ecc2d0f8c87394108a0b450e5e829bc3c760b61785670eb6137ad4cd0aa5a56b43afa0b7d0a3b8723c3e9ecc2d0f8c87394108ad4accad6c2005fd5ad9ad78d6852042aee1f194666766b7a99a1cd70f8c87395a99a1e3376887c6b7a99acc2d042282d1429ca08995246b5505a999feadea6685b5c2b1e1f190e72b53343c6681f4c756c292418baff2d0422856d4156a0b450aa2b38b5615ad2ad0b6b82ddc165e09af0e6782b3c11321591728a74ab7455ad4cd0f19b4513455b08015e5687c0428ee88acde56c26f5a99a94ad0ebe8723c113214e56a668552da95bb1752074652b6100209bd445687ed410ea14750e3a82fdc14fad4cd0aa5b95d4708988ad844ca3333e15b09cb25c96c2b6137a09b304be855f412461d2304b9bd633fe5b09bd5796855f42b6e1d0f41166bcb611321dc904d9becb412ba155d0b5b8783c165e1edf05bfb8f33f65b08010ee4b53342a96de2d0618b8cb42e021f010f088244428eef658f196c2004137acc2d0e4087664173217990fcc826bc3c021d01043e859f5a99a15b90a7282515d25a1cad7f16854bd325a15a130a8664b7825ad1ccf496ff8b42a5e912d0ad09fce4459a5b534614644b726c209e552fab04b616864c43043c7f8b7a99a154b7846778b6100208810a408723dec59ce2d9e809fce46089f62dea668552c2aee0c5d7d3ab53343c66154b57aab53342a961cad5e46b3835dfa23d01182285b9522ea1ef70b0782d4c107aa8b8c116c26f41366cc2d04be8248c3a4609734b3a730b7a99af7cd05cf87b7c187edfcd044cbe0b4189e1ce565887e0b618bad4cd0f198552df4ea970d6a668552c16863d011822827942dca17ef0b8f92d250aea68f104bd77f362b4208996a668552df4ea094557a87df363b9209b36a668552d539a095d0aae82dfc11321cbd051d878ec399609cb0a65874ec29d60a7b6a668552d8719e3cd84a783175a99a154b7d3aa57342b420945055e828ec12761ccb0ee58532c12569b88cae6e1735a99a1e330aa5afc330b9bd4cd0f198f404608a09e50b72b4293539bcccd044cb53342a96fa75796674736179215b36a66878cd3eeae1a559d2857c413caab15172ea615542223045450aaec542b0e1d8705c385a543d2a09950e7d85bec13f609a904f98249c114e1f27528a7cb363b92d4cd0aa5903a428f67be9053d70b363cba1eb7048785cbc14be09df04bf87dfd999bc2e16a6663337a99a1e330aa5b75d3a99bbf4d052487c6570eae875494687ffc11caf0cd0aff8223c3fbe157f0a7fae233e19bdcd96a3ab9c554e2a9875638aa966416c292897c486fd37aa9a1fff5aa6bf5342bfe1dff043b8223c291e16af0f578757c16be1fdf041f855fc3afe14ff0e7f856fc17fe174f052e82265f62a971528898795c13f61efb1166ab663fa9bdcd9682c8537c11fe17ff04c787bfc3c7e0baf422c6d5362f5ae54ceaa6c7b5c11329758f2a6c7ffdd09a164b0f258252c2a9609d5041a828d42c6adf15743aa4a3570eaee4d0bbb823dc3f9e0c2f0f97822bc155e1eaf0ed7a4233dc9b1fff6c26bd9358e2a14fefb26e9935a8eae715538aa61d50e29a64d8fff857fc3bfe088f0a4782d7c3fbe157f0ebf82ffd5462308d3cdfbec5412f6157b0e6585b2c3bb60a3b0535bd13511b2ed990ba787e74ed8a147efa26c7ffc173a165d0a3f85d3c89bedfa90f9eb35a55ad24012ec26c7ffd78f21cfef426c772413661fff57c682054182a163704fb8773c2f9e159f0f2f8757c2ebeef8d044cb6233df1bd0590a6f6be363b9209b30fffa0e3412ba155d0b5b8783c165e1f2f0f6f859fc2afe0b7f044cb9c54397a0a3b0f1d8732c139614cb0e9d853ac14f6c38d84a2af2e3071bd58d0fea826f41366fa7504be855f412461d237ac6c56dc3a1e9674eac6c226410021fff54c682204290217770e878223c391eff0d6a3a6a6363b921fff6746851dc3b5e15ff538a903a428f60a7b0e658272c13561e3b0f5e85af439ba3f24e746c2005cd1a1c810b6b852bdc91ae874f346c7ffdc51adf154946a6a343fbe14ff66cc66a37651a08f70fe7830bc115e0aaf48466ca378e2a987566cc64a363dae9758f146c26f43c66dc8d04be856dd32e9bc8de24688b33b91b0801564687c053ae9ac8d8400826f5821a1fb50a3a871d43f7a2664f246c78cd8219a48de5888313b891b0bfb52ba85fed3629b88d85b0bf663b11bfa754c46c251457da53753aba882fc1335f08da5a49310cc116a734c846c30042b7a0859062c829653171ff0d8f19b75d37e1bcf0d0afb82f3c173e165f7e7a73c372e1a1e5d048785cbc13befcf4cb86f3fd57a1a9b0d7d869f96439bdfb0d8adcb75d5e3ea0a2ecd86c783c165e1edf2d26874fc14761e3b0e658272c29961d3b0aad93c4db4629cc0de86c56e43b9209b37c06a443412ba155d0eae82cbcb49a0a3b0b1d878ed92b21ccb0b658272c29b61f5b27a9826f5a21a75590bfe8200c1399d10dc1ba826f3221b08015ebabd835821b080104de85d355eaa4b4926219822c3f32d874e706c72b4b842af80fb06c2004137a174d57aa92d249886608b0ecc82e642f321f990f008740410fa167d0b67a9cd42a5e099d1d21828ec2c761ccb0b65826ac17d681f5052482794186215f159d2b869530aa094550888b974159e453f0b4aa8b93f01b080104de87ed410ea14750e3a82fdc3dbe1fbd053e85fbc128abf4105b08313c13ca2665062e8e1142e6a1cb50edaac7539feb080104de85b142b72a7757cfa87ed410ea14750e3a85df417ee) (ReplayFast.packedGroup 3 0x8750a9b82cdc17ee1ff706178567c173e1edf04ef8777c17be1fdf061f828fc15bee66d0e6fb533429ca16c36a668552c3d1a1e5b0aad8756c399609cb0ee5826ac12f61e3b0b3d8dcc5e2e9df6d8fffad53536da1fe5049b877dc2f9e0a5f0f2f8257c3abe1f5f042faedb41132a66cddb6e19b534da179ecdb6c7ffde6da15ff0abf853fd1159f36d84d9b0b3586da09730adb8743d32e9c36d84d9ad53552da1de30b39851dc14ee1c8f0b47876bc11be16ff0edfb99b4297ed4cd0aa5bf1b481d2147b0e65826ac6e62a66cd4b6c77241366b54d6a66a22b412ba155d0b5b826dc3c1e150f0f978597c3cfe177f0b5fb99b43a7e14e54938b53342a960c35742c799b70cda9c6cd336f53342a96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb770fbb8773c179e0b2f0b97852bc395e16af04d7856bc3c5ee66d051785395a99a16c365769310d3ea9caed861a8dcc4e1220878d976c2004137a1fff5aa6b7db43f6a) (ReplayFast.packedGroup 0 0x400826f43ffeb54d6a66acbb42b321d9905cc85b5c13ae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b40 : f 40 = false) (b44 : f 44 = false) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 65, 77, 79, 80, 88, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 80 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h80 : (2 ^ 80 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h65, h77, h79, h80, h88, h97, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 80/2=40 by decide, show 80%2=0 by decide] at ek; simp [b40] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b40 : CertH5.Sinz.extAssign p w 40 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (40 : Nat) = CertH5.slot 39 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, true, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b38 b39 b40 b44 b48 b96 b103
