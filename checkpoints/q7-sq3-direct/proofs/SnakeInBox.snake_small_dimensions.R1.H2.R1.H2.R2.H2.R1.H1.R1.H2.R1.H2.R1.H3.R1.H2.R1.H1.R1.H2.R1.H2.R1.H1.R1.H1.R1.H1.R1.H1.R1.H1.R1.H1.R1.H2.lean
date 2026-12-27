import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 79724190736521))) (.fork (leaf 88520417992845) (.fork (leaf 88520417992841) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801122309) (.fork (leaf 99516339626117) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126943852662114104741478532))) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128104447402121) (leaf 128105521160357))) (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131403384971407) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460787))) (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65424633258023) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 44535120453701) (.fork (leaf 44535120453641) (leaf 44535120437257))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 129206509478091)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458639373)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 130305886871693) (leaf 130305886822541))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045637)))) (.fork (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 134704470319301) (leaf 134704738771141))) (.fork (leaf 134704738771093) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641470487) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804653084887) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 135804116164807) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 142662397308512430458470552))) (.fork (leaf 142662397308512430324252824) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 70925010329681)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 141303419363561))) (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 141303419314385)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 141303956300009))) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985967) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4292877) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))))) (.fork (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4292975) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (.fork (leaf 4407687) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4473273) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4522493) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))))) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))))) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2f1e216c008008bab47ff978f1bee084a604a70253c1d0c0744075f81d840f02078203c481e281e340f1e43c801e44145c0a6b6fb881df1bee809e62f4f580e853b8439d26fc1322be5829ae08008a6b45d5a3ffcbd3c5f4342a402a481d360e9e076b01db01e140f7f03e081f501f540fae07d783ecd1f6c0fb72fac1466c3cc578f10ca20d0a028b17d450b0c04a4b4415e3c4685015a10d708d73435d21a281a34068e034d01b601b260dae0873d6d587ff97ca90a380e9603a601da01da60f0607c701f201f2407ca47cb81f3015965f2e44c70ff9c09484bb46f504abf8535a3cb909e45e9e81890fff2f9281ff01fcc07f8bd8f0bab6f1e37a78bca65f0b45db8307c1d5e0eb203ba03bac1e360f9307f995ad8bd4607e24535b7a78094856df42c302c3c99c409e62b778f3a85d5a32cdbc788d0a2f73a18c00cc00eb703bc032dc197604a4051717a80325e8daa46d5a1b591b5e868a068b834681a3e0689034d01b181b140d930699935c4bcacb8a61db182c3c174e99e7172d04784659b7b1d16de05b8075501d580ee20ee6078b03e3c0fe00fea2f51829adbc788d0a2f4f01290bd400ba743f021b210d14068926b9335c40b0c0b0f19c482798adde3cdebc7884a405170100114d68fff2e79178f11a145e9e2f4417a8910f40741074383a5c1d56075803ad21d70100c5ea32f5001d4113cc56ef2c4f22c781d1684322c3e83a39186e044a0535b7a7980757a7a5ad578f11a1561aebc788d0aafef05d647ff82a3c17a4074e076b81e100f800fab03ec03ec80fb487dc07dd0129014d689e62f1e219441a140b5e2bfbda1a8200211e114d68fff022d022d8116e074203b003b481dae0772077503bb91de4568a076322798bc788d0a2f2a17998ab764ea2023b234b90d308d334345034681a3e06d806c9836beb6ad78f11a140476469721a611a66868a068d0347c0db00d9306d795b550b0c05882b5c0edbaf1e23428c4bc16c2f1e4196916dc066e075581dc80f140f1707c703ea80fe207f207f581fd809485e3c4328834280b6011e42b98356e80b0c59df0fc30fff025215a98ac9c56a32d59157dc1ffe5cf22efb2263814565e0c03fe03fe81ddc0eef078f83e581f6607da07f301fe01fe407e847fdb7834bc208b672af8ac7490e748e7746dd81b800e280dbf072b12d1c1ffe12070dd8216387f1c3f1e1ffe0b5f1fc6584184ebdb80ac1a978150ec00f0a078b03c6c0f2552deb8ea56a72b0016284abfe56ae2b52157f8a73c07de0535a2798abf855e405afda6787ff977c8bb9ad8a11ddf04014535a17591ffe5cf204a90254c0ec00f07078503c581e36078e078fa1e481e4c07944787b2d541df4860c0279028d8aa9e899f6a9a82d9c1be486fa46dd81b800e740e662a6a15d189ae4c1590f0d08f24535a19691ffe5cf22e3a973dc0ff80ffa077703e581f6607da07f301fe00fd08ffb43cf228d897665cfc05af973f8abe285b207edb75b10a7858696c263612410de08730a66ae1bc673c389c06dd21b791b7e86e16a50036ec1b7c06e00371037380de00deb06f9037f80e1c07020713838ec1cdc06ee06fd81c1831085d732ec0a112808b088a70453026a8091885280cc6a26e9137c859a080d230e8382c32be1ffe04d403d536c0509d807b45d030229c097c13fd44bf813a90c7c0c4e546b0c7f24739743413d4197f44cb8257ed80d759d0a700a73053b16136096d61a5b098d8490219021bc299a8ae61c378ce7871380dba436f236fd0dc2d4a006dd836f80dc006e206e70385c0e1c07090713838ec0ddc07060c42014500800dd45468d01a300d30791a08f088f247ff834dc0d400d6706c58364c1b665d3003d52112808b088970453822980f68848c448d0241d14b76b1214d68bab42eb219691ffe5cf204d5974011a5c868a06bf8365873480590053da2958151cdd0d027a174441ef492b905e9a17a80c7c0bbe4657a2adc190c064c08301073823c232cd14b4052c59bd08f24535a196918fe0a4f0527032bd19bc848c433f14e9019fc08a6161508ef652f08ee98e936125c4e421dc16ce55f1468302d7ec34d4e78b06a56ae2afa01f7a0c0c2c980b5c04014535a17591ffe5c6946830341c0d080d0a029c029cc14ec053c053d15938ad465ab22b53172dd12a4095303b001d881e0e0f0a078b03c5c1e36078e078fa1e481e4c0794495f8470d0db08db243450345c1a5c06c10364034fc23c854b86e5ca28d80c18099f46f921be91b7606e0039d0399aa6a55648b91b57861ffe5c752e59b57f83fc57220b94ed8352b5394e78ac0058a12aff95a900fbc5ab4607f13b287ff81ff01ff40eee077783e581f6607da07f303f9c1ff6cbb808e1b1234abe286d846d921a281a2e06c10364034fc9ae48fff05b303f6d825ad2f542e814beca5f8c0d61ffe5c7e03fe03fe81ddc0eef07cb03ecc0fb40fe7b8e758352b5394e78abea58a12aff95a90ad5c07deb8dd0fff2acf8ff287ff971b81fcc12bf26b893b2a9cf15800ab2055f42af287a087ff970e10a380e9603a601da01da60781078303dfc0f800f8e03e403e480f948f9703e6170e514d689e62e1e903101e5c85162e27a29deb47570f87b965c404345036588dac86ba46bb21a381a3e0dae06a58195109948c724b530d46035c5c0c8d67068982c3103101e5cda49a00304a4ad4d04784659a3ffcb81c8b6e05b7816e01d54075603b883b980f120f1607c781f501f560fdf03f803f990fe80fea2e0ba1618b82a8a2a031d029ad13cc40c42e0921a250d140daa0ca905d26e0a01292b00428a80c7568721e6eda0d42c4158142e9414500949702e3c54132a08008fff2df1210200812045a03a101d801da40ed703b901dd01dd40eee477915a9db7e085862dfb95fd876dc29ad15cc5bf32ba10ec68535a2798ad713a86aea0dbe544c702c7823c856b80437029ad94d889db2d1087648535a3b1909e55d3e14d68bab4659a3ffcb42e5bbe45dd81778197e0eb7075d03bcc0f240f9a03ee03fac0ff405d802ed01ff1abfe992f46d521a280d125bc40d1822798ae703dcb1e7d05862de003cf924ce68c214d684f2714104004535a2ead1ffe5b98420501298129c094f074301d100ec2078203c201e280f180f1a078f35a8d0ca25ba303be213c8ae70858602c416804785c29adb73c57520785b28fed0ec29ad0b0c5b9942190279ac09569267d043ffcb4f8564e2d5916b041dde0f1f07cb03ecc0fb40fe703fc03fc81ff6db8342c312ee09ae20fff09d392d125da56b0d15cc5424b6ff086e96af0acb0535a17590cb48fff05cf16174b080079e451b0ce7870de389c2a500c748b0b8d42842190533510de4bb449d28689c1b7486de46dfa36ec1b7c06e006e7037c81bfc070e0388838cc0e480e6a03810396c0ddc0dfb02da26210167c5b0f2d88927bcb66089972da022efc158c0c9a0847a32bd0c4c0c4b04d50337919d40c7b033b06629bd3c17591966865a47ff82f4d20340beb03d5232bd2a4e052203270325c74148f7a655e0cde82eb23ffc133edb2005e9b6b700f54daf7023c21a681a7c06d809cf2241d0d30abc59c210fff04bf813040f688f7a452b96bd90d14069a06bf83658273c91ee0697a435ad6d429bcb61d6beab5ee1a26132e4e582d80a112812be04b1080d21161158c108f553022bfc18742bce1ffe07aa426a013b00f6888a71d0304e884cfb6bd50d34868a0697540b823c223c90bac8fff09cf234b91a5e868a068b835fc1b2c0d3b0361047b8b5b40bd36d6e01ea909d807b4445381161110e089324e093d5822501870b1fc1001175685d647ff82fb80c04097f026082ef9195e87b447bd22a7c0c6c49c002cb28bf8890c8b9f040b2235c0898c0ce0b906f8e1ffe57f61f8f5abb478383c281e2e0f1b2d5ada90aaff14e78ad4856ae2afa96a010b156ac6abe857410f410e87aacf5a8f2d4f957f8ab3e556729cf15a90b14207de2b4501e81b5008a6b457316a8513cd5ae214d689e6b05704014535a175912a40953074383c281e36078e03ca36a41a97084f2030615d204cfd5fd83c3429ad150e5a88474383c281e3654b40f2955fe2acf9559ca73c56a42c5081f78b4fe57f61f970ae62d3395bbc3d0429ad1ffe06512d322307c1d5e0eb2077583c6c1f2607d803f881fe1ad6c07e26ba1029ad1e7489e62b5c93a8ab6fc2b2cad1c886e957d04004535a3ffcb48e85862d27a203c10f40741074383a5c0e9c0eab03ac01d69ad140e8b44f315a30161e57f799c559d047ff83c280f820faf2d100fb38535a279ab46410011756da4142a402a481d37678ab46a57304535a3ffc10f40741074383a5c0e9c0eab03ac159dc3ad429ad1ffe098e2ce6a21e80e820e87074b81d381d56075803ad35d1513cc0b1e2b5c021b8368089db0747230dd807c29ad0b100f9f44f35a0c86c9a3469f09c1f080fa0858ab41905d647ff817a018be075c03c883edc1fe60ffa6ce855938565d9ce820022eadb3e0840a04a70253c0e88076103c201e28145c56b82c09210c8adde077c44c9a35190d488d4a4345034680d1c06d806c9836b894364caaadab040045d5b677d151e0548054903a780ed80faa2b5c16784adde07986671568e887b85688587928f82b45674d1d3e07d60565967601e648516b0dd098e2ceaa10cace8c28b8b3a163c6145c59d0b389510bae6149d126b89aa08587d7eea4e89571024ce1a4409cf234b90d1406d82ae639128479229ad0cb4d91245b9816e816ec0b77075703b9c090c0488066701f99b2a88aa62cc8a306810ee59ad6b88a2a2814675cbeb3568dbbb33f0a6b4375037c80e280e330390839a80adc857868b0030c8ab97601614d685d6471d0394cb3240bd34619015e10e34d71a46df02a280e655e1e157d5bca0bac879c6cb8165f9240e918a06dd237191b760dc72bee01c501c660721039603f5d15b485785fd811f18200b65b920748e534396236ec1b8e071407198371815b6d1600415a1586cb7c16c4afb83f5e08028a6b6bee03f5d23a685b1038a238a938dc3df006dd836f81b740e46072981c680e445160059ba20ad0ac2122f45a9a70e910b40546116559522c37079c8535b64f1299a8dba436f236fd1b8c8dbb06df01b801b8e0e33039881c081bf6072c2523813506a02578743d421502c95c29adb254b5014729a1ca91cacd77c46dd836f80dc00a7f071981c081bf64a47026a01ea165b3646a14d6d91903d436469189408a702c2238e91c768dbb06df037380e62072a04592151abc3d5ea03d9429ad08944a47514e21c690a8c0dbe332955ca2c8516434b1b884329faf590b0763d6b8843bd8dc8200a23c908800441044301d191d4cd7306c7f95dd90865442e154c0c1a2c79230c80c3405d66bad8671817a68abe0583a38e9a5dc38ee6a202bce1ffe58dc474b03b4c0f020f0603e003e480f9487cc2c6f9638115cc56ef2b5c03cb99d435a3aafec3e1a0b0c0b1e2b448f8682eb219691ffe58b745e581798179c0c27030a01d600eec0f1a07f92199819a4559f43289631d0b0c0b1e2b448fc6ac62956e87e3429adae60d8bc062da1500150c05461e9da2c3ebc6c1cc50e688dbb06e38374ec02410051ffe589e4413810500e8207610777b6280b142d8a2457315cc1145c58a50763a2c3c1597338a131c0acb2abc5769ab56876ea9cf0ef782c302c7abaa410011ffe5876440703a1c0e9c075a43ae02018aace86512c4821618163d5d16b11a574542c40750857315bbcad700e8b428b029ad10dc587d074721128186e587e42a30150894f6621261b0c55613b64b4f20518f5b8494424c6486dd6d587ff960ec1ff40f1e078f81f680fd0d86cb0d3578e2671571b8517155e09ae2eb9a14d68fff07fdb61100f3c8a362c2482b2cb098b39e2a5001452c2e42c3eb7843ffc6bde374c2a518134909a2d4a503da271dc0f548f7a65d7a13b00a440a57095fcd7187ff83f1d0b11592a0b0c0acb07ff92ed1ab712d5a1ffe583d2add92d5810dc4ec119c4c97d85b3957bea4fc1759b02456a32c1a960cd17a5591e0bac85e8ab27582a29cf103100f408acb2add83f2d163c4f2ead1d04014535a175912a4095303ca23c3da970cb55051b01830aa64899e6aa7a37c90df48b6706dd81b800e740e662a6a135c933df1e22b00c84a603c201e4415ee0b1a2b460e2800ef8886e2ba9a162265542bdec014234ab89436e81bb47226afa457e72a5c02c68afea57f72ae295cc178028a2e2abc4d71857301622b44d5fc515cc57ed079fd68caae283cfcad703cce7b9732aaafd6d5fd1f9554b82b46156ec99c55cc2080285d6454b02a5c17a40fba05e503cc90a2c0b1a2afed7daabd88499e55341f41af400f5e6bcd827681e94d5780933bda5abe502c68af9cd6190fa157cb1c50356e87e5556e83c34100514d685d6457302c78af70895204a9812a87b8a5796077fa26790a2005441ee301df909d95e1a080285d66bd922a58152e0fbaaf4f3cadaddf06894346234790d140d1a068f836a81b660d9aab6b04ecaf110bca2bd003d79af360f4a4276028babcbc3128114e53314c6795d71735c30dc089433c61db599a0abc40f4a8479237c90df48dbb0370037680dd0188477770b0fae610a6b59d58316d0a800a86aecf0af7af0d4d8c0bad05221d73335c5aecc12bf5b598ec640a5c0ca76ace86548729a1cb11b760dc706e70371a72cc100511e48fff02090209808800441048b0245c1d660eb6475d95d743a355cc19ae3050e0a8cf2d217568689468f21a281a3e0daa06cd0f6f436c8329e66fd372e774240461ca68e5646dd81b800e620e7708089c70ab44876e843748af857315a96b44d5a2476dc3ffc08b40ed203b903ba81ddc8ef2addf0df2499749a982c53ace820022038ad121d4209e55bbeae70878203e083e4c1f3456ae43288342893795cc28188878a07d501fc41fd655f5468515bc4145d5c6e080285d646dd2371934ea8dbb06e3830dc18640deb06f901c500e62072c05e9a18b90c000bff02682d5982b742b2eb70438cd0e348dbb06df038e81ca60df3071511df83208b3b82eb22e781b7486de46e3236ec1b7c0dc706f901c501c66072403760391c0e5804d24268b5bd417a6ca2b026081808180c047202b722b7916ac0aa616d505d64619017d82bc418882c1419464ddd4d266b9429ad89ee40c342a002a18151405460808a61981cee8e7a43700371c1b7e0ddf8bb956dc9ae555fe6b5b15b503f141a250d18868a068d01b201b540db32aa806548535a2ead176e55fe45af15aec1e7484f20535b13dc81868540054302a280a8c10114c33039dd1cf4c8af43700371c08640dbf06efc87f8535a279ab4742c6c942aca93ab5104a402d8029adad6089e602c4568e8535b466c79d54e787cf411680e820761076983b981de757f6a73c3bda1fff594682b35a7ea73c3eee1ffe04a6078f34e78793c10011ffe040a025303a180e88076103c101e100f140f1a078f21e4423c84b5923b6b0312618c2b2c10dd20f2ab90918a9427519b14d704784535a3ffc15965676443d0120409040741074383a5c0e9c0eab03ac01d691d6e075c2add9466c745d58e5131c565d2b2f21458acda876807cb8ff9e5da432cdacc2866003bc064bd1b548daf43450347c0d120d331ee59927aab6a1dc4ac0a79aeacab596a1e0c0f1603c9555c87ff81ff01ddc07ca07f3556bab00157fca73c07ceab770f0603e534e783e7410051ffe04122acf0eb687ff959190fb4d39e0fbd0fff2b2081ff01ddc0fe6abe1559329cf1567cabe807a0477b83fbc1f3d031214d68fff2b17211680e840760076903b5c0ee40eea28d28eeeab1523c181e2c0792ab750fff2b1281ff00f940fe6ab7556172b1023b4c0f800f92ac2956192b0d956e91de607faac0f0ee603f8560c87d581f72add41d300eac0ebaab750a6b6b0395830ab74851c07c701f30a3363cba14d68b6e07c783fa8a3363cde14d68c5fa33d06c8434501a241b2c3dcb28cf539e1fdd539e0ffd539e1fed0d0aab9b0b1f2afca10caae454d28ab8e1eb21e2e0fe769cf0fef8535b4e7809e41e82a95b50a2ab712ed263a4873a473ba39e91b7606e006e3837381b7e0ddfa741058671410b5f02c4156e2399c100514d685d647ff820a812a40953025503a281e0e078e078fa3c9810360bc603c421e5196aa0efa451b553882d855ba8a8c8cb385199c369cc8b55e0933d56da4e9551802075284e094952de19668d37469d234681a3e55555f09b55510db4545e131d56360b1055b34252105666b8d4ba081d4329d955819520b1055b00873ca3485d5a1a691a6e868a068d01ae00d1806cc3fa949d44d43040e91ca6872c46dd8371c1b9c0dc69585539e1fef539e1d7d0d164346234791a2e0d1a068f81b501b660d9a254e0c92a9cf0ffe853b014f00a700a732a5f4a828573155e51a0c0d0a2ac3a1622aae4100108f08fff2ab381620a69888b6045d03b5c0ee40eea077723bd997a9432e0b1155b60d12868c468f21a281a340d1f06d5036cc1b340654654e0ca7aab495580aab85567a6990fff2ab28eee87ff955443ad55570aac0539e2aa883bda9a641458aaba555aa699086e29e90e8703b0534c8200211e1116c0588043741d0836b0ca785d5a1b309384f84ea73c1d7a9534329e0ca20b1a2a9e155291d0f5342a9a0840142eb2129812a4095303b003c181e140f16078d81e48133e04a4a971065a46f921be9972e37da167c54d12a988f0f82d7016b01e1ed4d10f1104a402d71537d182e0b662a788267c1df48a2b058f9548513b609da03bf23bfd9582f772a9e484320933a1a251a2c868c468db2ee10d140d17068d01a380d6406c10364034fc1a6e0db303600470c23dc54f603c332b040efcd5054737a6e9aa7fc11e11964863611730241d578b3af61ce48e73437001b880dd00e66038b022cd9690317a15cc055e090f2f86a5ce44eca5a1c19691be48df3437d237d91b760dbe037001b880e740e6b0733039cc196493470321233a8163e317aa97a0efa43060267d1be486fa46dd81b800e740e6626b9a16180b103ace0f0d54cf0252539e8200a1759094c095204a983a1c0ec00f06078503c581e3607920252152f1182e060c2a5e8efa895fbdcb8515d4b08535b52d813cc099f077d2289ea58c37c9a70237da0a200a36077d22b2c16be086e2751cbb487ff94e780eb40eee078f03ecc0fb40b5fa93f0a6b44ef54a18535a13ba06fc47c8268d4e882eb429ada8a6545742c31525d9766898e04efd45687ff95208a91ad43203cf35159a8c04b47089c8481ea18417591ffe0588058783f1d99c4079e59cf14e88a7fc9139299b0a6b47ff814400a880a7e02a0828d81464051a03cf23de92a4e11c325a1a276813b607b443d5351b47f0e4ec199c50fff2a3012d1ca860920746dd236ec1cde4b1f07edb51501f8e88a795d70e53472b21cb11b7606e006e3837380ddc0dc695f70acb97690fff297e87aa82254af8821915088a87e0a6b42eb23ffc10dc4d7143cf21a3182b20a36068d03f1da3aa0fdb458b0ce7870de53a221970a6b42eb23ffc0b0c086e03cf228d80b1053fe47e3a3038182c339e17a70c1b08d91c118535af7c0a858854495c7113924d7903fd34ec6ec21ffe07e842d71508513ae539f44374bb38535a3ffca8368510051b14fd83cf417591ffe53f529fb81e79a8188c0e060b14fcd17a6cd7165dc216180b10339e1f8f5409a7ff08ca028a08ef82c612e9d88ec0dbb06dd037683932b5ef037428d6e97fd35cd1ffe058602c403f1d88ec386f1af7d2ff8515821ba9d4410c8a7d285d647ff82b2c8f30858605878162099c4079e5a32d3a282eb219691ffe53a903cf22b2c9768858602c403f1d10de14cd623b0e1bc1b7486de46dfa44000cb08cb246dd836f80dc0063606e7037c80e1c06f8070d8389c1c760e6e0377039dc119405140c4204350957608ef69d2034b91a5e868a068b81a681abc53b2027e22558133e8602026321941114ea8da08f08a6b432d21484148c0a8e4483a33fc740d040614560acb277d93b04958113820bac860115950c0e060b0bd382c61c99a5ac4bb38200a29ad0bac86882992a2a3c0a940a96054b81d381d3e0ed7076d01e100f8007c207d581f580fb00fb203ee03ee8081c041002f102f28a68e09e6058d537d86dd81b880e740e73900f0a6b69a683cc90c180a360535b4d7497384bb445af810c89ae28689434632ee082b2068a068d01f490fa086c8069b836cc238622af05d52f8890b780c47220baeea91294ee8616ae53592997135c63b6c1a250d18cbb80345034680fa486c8069b836cc0b6411c311578fa78565cd4aa0ac8f72e8064276e5ac41a2594721a3214d68586056582c3c0b1007d044f302d7c99c43c014799210c80c1853341d67239e977428dc706ef98848535af6811294ee7614d6bb09453fbbb7843b8f785972287144715a36ec0dc00dda0c42102f82eb21969a6008c27030a0336819b60758075983ba80eec07fa29882305c0c180f3b66a521618161e058805afcce2a5a7018b10e62873446dd8371c1b740dda06e992201086414cd090383ced97688b5f9f430acba5d504d265dc84d184edcb578463047682002212808e805a0040b220bc59741001174c91f84236024e908ec8424823f0dbb06df01cc41cec5426a0000b5fa5bf0e53472b21cb11b7606e006e3837380ddc0dc69101510828dba10c823c80a6b42eb21969a5988c67031a0335c0cd80ebb03bd03cfd146c387f4737b3f8073954b1d08b40742076901dca0bb423c914d6865a69551492516dc0b7302dd02ddc1d560eae077381e281f1c0faa03f883fac0fcc879c4306028d8a2ec4d71434622c681a3447a706d9934b47ebc23c914d6865a428e028f8147e0520074b83a680ed4078203e083e3c1f260f9a07c523cbd0c180a362929216180b100b0f056706f6c7f668f8742d90fe240a284d7144358219c9cd84e0d03e323d1d0d128d1643462346d221484d243d7336a90d140d17068d01a3812e4095602760394d0d2406a8035701ac80d8806c8034a035581b0e0d3706d98356c0d800dbb08e1816400e620c5e4317218580c3c525b02d222e9d93f422914bfb0478513002e3c0b9009c74483a48a814ae2a6113654d71434622c681a343fb346d9816c8238647880f8d52314306103d124e80f3e074581e601e5c0f3a03a303cdc0ef80e53472b21cb11b7606e006e3837380ddc0dc6207f935c582b33baa08f08a6b4659b4798a3e48a3628f7a1d040ec20ed303b603b981dd60edf68ea21620161e0ace02c3132e50edc85b224d4910500ee084d266b8a25580d128d1643462346d0a28068a068b834680d1c0d2e03570361c1a6e0db306ad81b000b2051fa45c7817200cc8890745258118808ec89f3423709e782d222d29190c046e023a032bd13ce063613ef0f3728f22161a6fa547b510f503128188874c074f01d58a37e858802c34dcb875d03bce149d46e4a3c0887a03a0c179a8ea03cb81e740746076381df09ae28b1a20ac83ccd9515401e1b6734b6a3a2874c0769c0c4a8df903110ec20eeb076fb35c50d12868c60ac82c680d140d1a03b7326d40d900d3706d9946e83b841d101d644d7160ac82c6a6e5c470d157c3a780ed905d214d6d1ab474d83a781dac07c107d503ed81f6e079842791050e41e429ada346845a03a103b480ee40ef228cd8ec68535b466918be0eba077983e681fd60f3e427940c48535b464ca312851c03a603e389fb03cba14d6887a03a083a5c1d56075c0745a28d809e44143980d08f24535a196923c8515e45b702dcc0b740b77075703b9c0f1407f103fb01f990f38860c051b12ed10b0c058803f0b269045384e6c0a6681ea1221484d26743a10051ca6872a46dd836f81c660e3b28b0020ad08a20430160d0aae02240af28200a23c914d6865a45cf14431147c0a3f029003a680ed4078207c783e4c1f36090f033503e291e5ecbb44306028d80b0c05881fd9a3e1d0b643f8924d2139b09c1a07c647a3a53340a28110a426921eb9825a097204ab013b0823c0f6f4260071dd10568e5343952148837e204160224036ec1b7c0dce0398838ec1ca408af4317231790b9c0897057f818581364d1104344a346d0d14068e0349034b80d5c06b206ad84e2022341001102ccea0046dc724a5da216180b100b0f78030a6b45d5a32cd131c50f745db817700cc40eaf03ba03bac1f2607f107f9827989876886ea19d04786874224180a380e9603b403b4c1efe0f8e07cb81f307fce0a6b44f31433a3c1d43791d56077203c503ea81fd6086e276082c689dc92ed20800d0cb420503a180e880ebf03b081e080f12079003c883c3910dc0a6b44f3110f1956e058602c44a8ea773143191d2e0ed207cd4d4aa805047901634086e0200211e1a13e8409045b01d080ef00ef205158927111de853c04ed827680d308d3243b223b2d1a34068e06c981ae80ba8856a42e302acc98b84a6b06250229c1614932d071d303d02210417ea132887a074f01d581d74500c5a270bab4659b4038a0ca8bbb0318031980cc00eb702ed028ac14d68af7283ba14f013b609da0c6c83d591ed4c37706250229ca0f83e071f2f8621094c68a7e948d40f44c93a4cb51a648ab3477b047861ccb2c950d128d164346229cc0d140d17068d034b80d70278d06b7834dc0ad48abb4dd8ca5f8200211e111e48a6b432d32ed1101e048203a930a350a200544053f015041464051a0749b405115cc501b116290aa5812c4a6b0753b40cc37d4be071f0521cc50e64873446dd836f81b8e0de6037e039fc1bfe0dd3207a9298c19bc89aa0932313047f6408ab02462db94c36c19690c080c0f207a2a4181ca6872a472b236ec1b7c06e006e7037ac1bfc07400377037ec3932ca63207a826a819bcbfb2061b12b5829e02768855287486531a37399518f97e0ea0b15507472e76413b612850e910c5f03ae4bb49eeea14f251a411680e820ef39a9540f74302103d152020e534b17c87f82c44ea182eb21969164c4fd6462f8319c0c680cd7033601d701d760ef203bd01e440f980fb707f503fcc16b44fdb67f0a16180b104b4b07e533f9410dc3cfe14d6860c051b0e1bc657d2ee26b8c36ec0dc00dba06ed01ba2440429ad9f0c0f3f42791050e5da53afd0c1840f44729a39590e588dbb03700371c1b9c0e330377037189f74851c074b01d300ed00ed307c703e5c1e5c8b5a27de93e865da429ad086409e691010a6b45d5a32cd9f208bbb02ef018c00c640cbf033003adc1d740778077983e681fd60f3e45ad13e8908643dcb4344a279890ff31fa9f3e858602c449f0a7ce029ad13cd3e66153621c2486b8ad683f222c7814564f9344ed90ddc7ab52c950a700a735b934f8345b703aac0ee4078a07d501fc40f388b5a043713c2114ec053c95050400423c33dad08100409022d022d81174048003a103b480ee80ec645ad12f501db691e427b8210ca43fd3db90b0d3d56493889db279607648200211e114d6cf4f44070203c10f4087b021f021f810fe048203a083a5c1d5e0e8b45ad027989d804f5442c301620161f2a3a9a6e40b243a82276c9e583a3a14d68bab4659b3ce10bb80662075903bac1f260f3a45ad027989d804f3d03f122c78914ecab799c50ae605bd01620153640b526814ef544eb814f00a744f2b479ba2d689a88858602c402c3c10dd32aa163ccb2a08008bab45ad13c710a900a92074f01db00f8207986440210c815a6c148651f4ee5a77ca276c10dc040045d5b3c21129c094f03a201d840f040efb44c9a62100d488d1a06c982c6834f62f371e174ec1277d82c6867124bb8269511b591b2c86cc4345034680d900d3745690588054dcd4d879781d181d8e077c9dd94ee903cc03cbc0e8c0ec7079b81df016b411e427601050e3cc521fc799c16b89dc6cd444587816180b11338a23c8040045d5b3b389d92894e04a781d100ec207822760026491a8c86a44345034680d3406d806c98470c14572d461d3c076c03e092201086528aa10dc04005eee93b0416344caa25dc134aa4ce42c3cfcec10ca440429ad13cd3af2144eafee11e48a6b432d3349516ae4e5745b702dcc0b740b77075583ab80ee40ee703c503e381f5407f107f593a690a200a3603ce221b89806bf8702c302c3e6714100108028ab302ae02c195c04205a173c4c0342c302c3c0b104ce203f0a8a700f38c9a403d4253349c4805b46734b39b0221484d267421037c9cec84ec0f6504014729a1ca91b760dbe0388838cc1c764e5805792112008ac082b45638b06a06f871dc0f64851407bb2148814ae12bf26b88f8a1c71417591be4c9ad0df505d64a8a939651b9e86e846e9a36f80dc00dc7037b01be80e6804d2646f84494256e317a528e100664b210069b0a858602c402c3c99504e4c2723a21e80e820e97268a8750822d01d081da43e0a60624d138479229ad0cb48b9e27060ce249954bc01451b01470147c0a3f029003a680ed4078203e083e3c1f260f875fc4926901e8e94cd270681eb909d8051409d284ec8344e4e0e2712016d1167d38620e488e4a4725a1c991b760dbe037001b881ca606f60733037da65e527bc9c2a9c730d35047849cf2241d0d308a5b068d0359d5fdc71cc344c229e4cfc10c8159e0ace26ff138049c0687c107c783e4e6fdcf8299b96b44e0ed80ee60775cdfb828e01d301da6f82a9bf2898e99634df466f921d100ec207829a4d0f2f03a34cac823c229ad173c0a360ded937249b9640c443b7271c188280e664370135c51c96068943462346d1194051402da21a281a34068e059f034b80d820d370360047b808ec8b2e42cc216f80c6c09075c3fa235c0c9c3b3e7c68ba5b0ea308f2432d22e78147c0a3f029003a680ed40f8766b8afe240d128d16468da34791e8e868a068b81a381a3e06c106cf01b001b344daa4729a36ec0e4805b4459f047ba6d34444d9b2c8dbb02764bb685d5a394d1b760df20398839bc2214862e44b901878997486361c3fa321817ee0c76177d05d64889a36ec0e0232d903d73362d0df486e00733048c59d1c442909a49c77028a0148882223dbe9af8851c074b83b480f0407c107c783e4c1f3535ce9ae0845a03a081d841da6076c077303bac1de64bb825da30a40200535b50eac0eba98530bab6062135989ac28bb703ba1352879d4100108f08406024103ade629535109ab28ed607bf83ed80f30cd2a04374d2c8200211e19a9e8408045b022e811fe077825ea1317076dd35309a93314e9a542b5a0f20077c44374bb485d5a32cd0c6006320330cc9083b881e240fa807f40f35a3cdd0d908d934345034680d120d9606b9cd1a85bd02a6c15d486bc46bd21a281a2e06d806c90470cd3dc470e3c4410019a502eae0d70932021ef054805490ad2a0618f0ba68922db81d54075603b883b981f1e07f405ad1346482c920f27b971b5a0b0c0588058781f817c14c0c302194caaa64fa16180b5c04014479229ad0bac865a42c402c3c99c28b7302dd02ddc1d5c0ee7066701f85453849a4267101e71146c14cd25e70442909a4ccc525dca32c90cb08e53439522fac0c040dbb06df01cc41cd406f8071d818b90c848c4a08dd070d8098c885b160d086e671308f24535a17590cb4ccb144c7028d8979c4cb9451f014801d34076a066783e1d7f1249a40a668442909a4ccc5065932ee517d60e5346dd839a813d6190a1cde87384739236ec1b7c06e0072981bd81ccc1c7c1f180c5e846505989e00a71740864111365dea36ec0dc0073a82892d132655210c89956086e0763be0a84370f2f99c483cbe54743ae81de60f9a07f581620161e07e460618ffa254742ead1966cc6f45dd817780c600632033083adc1d740778077983e681fd60b5a264283cf97fd00a2b12b924e940a7809db0d3d83d5986ee1f920800cc7b44358219c102cc0c30344a1f910d1406c1438540c303f228709478a86c14361229d80d140d17034481a681a5e4e7a080084784535a16b898064c29262ba10200812045a045b022e811fe0ed203ba12f501db6cc5c451b4c1d8763221b8493889db204c8764a615931490e820eeb2619cbb48200211e114d6cc3c44070203c10f6043e043f021fc09020e97075783a2d10dc4c06605c102c90a88075044ed90400747530d117568cb342ee033181f260f3a443744e2a41e2ff9c9770040044358219c10dc077c03cc08168535a28da60941001080288f24208821e8122c074203a201d301d3c0eb225fdcab68200211e19824845a045b022e811fe0ed203ba12f5081863b6e0800cc0943a081d841da6076c077592ee085212ed297f48432241e211e109020e9781ab0400475581dc80f140f8e07d501fc4913ecbb88521040045d5b2f7497ce85dc05dd03abc1f2648a744358219c102cc0c30344a1f890d140b7a054d81af09a052f951d2f031297c6851c8189040065dc103110f0407c12148489f8200211e1116c08ba047f83b480ee84bd425e28edb85bd02a6c49b28b2e48e1a437c360c37c90df48df646dd81b800dc40e530733039cd163c1628935204d242c5126a438ba441425dc910a837d039c8221484d2606c05d6834627f0e3b241eb90e02cb6616bf264e14d68fff04f3013c43cf43ffc09a484d1606f871dc1ef48514208907b48200a37c80e281c2142692134515be8ade439621088086044ee0cb48ada438a238ad0e2c8dbb037001b880e740e6607399c2a9ef0a1c511c548e2b438b238b91b760dbe037001b881b8e0dd706f781c200e6c073a06eb01bd81c1e0e1f0733039cc1bee062e4885213490970865a65b4833790cfc0681094421961195e8b66027f027f80a1c931711cd08f24535a196919940a4f063d8e1fd19648b6605b381941142c0a171c5da723c54744790940b2ad614572b3214572b3a162c3f1e14d68fff078fa1a203ca42d6896448ace161ebbda14d68fff04f30ff28535a3ffc13cc3fea15de2b7e0bac860603050bd382c48fc78535a2ead19668fff25672317c0c620eba077981e481f3407dc07f581fe80ff8cb2a259601ff90d104b2d05af92c8921ec2c5e509c16c02ad264be964a8c1703ff216c02ad2329e16be4b220c6cc39982c302c3c0b10af020802cac8258c8481c7bf810487c1705d646dd21b791b760dbe06e701ba80e28072103760391c93748438021d12c1017a6863e0555032b915b485a825e908f242b00326815b48cae4599016a916a4893f08e50a6b44ef8481e55a4f82d240e843a06dd236fd1b7606e006e7037ac1bfc0dfb022c26684941c2cf882208d2e434c21a281a34069a06c9cae29f08ca97823c2481d0874043806dd21b791b760dbe06e701bb01bce04584473822487bc684980250a241d0b8c0b7f174f0acb05afbe1e856582d7c7f144abf45770e534396236ec1b8e0dc609039bd688c51c89822549a782c3338982c349f0a55b82c699c4c2969150429ad146406584e0a8cb2858782d7e399c2c7e4e946210116688b24200a23c9111e0892082e882b85d5a32cd0c880c8b0332231b85df529651b2c86cc46cd21a281a340d1f0697034dc1a3d29921756b98e19670cb345d5244682ea4161837acbdf006ddbe1283040315c18a60c5606051a2099c483cede00c36ec1ca703d21bb486ee46efa36ec0dc00dc7039883958d3f414e014e611c3493e04afc132cad0f099505d646ed237797c0e8dbb0371037f80e6206fe062da31280bf809aa0c15217c895b42d6cda041ce91cee8dbb037001cc41cac40f437d505ac82430c4a04538c5ad1124116246c0241e08f085221d05211881266241e17568cb35c5301951194e8c8b032202ef918dc0664436c236cd0db4868a068d0347c1a5c068c82450c3733193e0706250229c3108045858af222498c2c2c78785c1ae11ae6868a068d0364e50dc1a281a3406c8069b836ccfc2c2ead3f8a41590fed82ea90ba89469434501ae0fea413088854100117568a8f02a402a481d3c076c078501f040fa80faa07d703ebc1f6c0fb794350b0f91674a0f07ddb27d894228c1794270a6b44f349f38535a279a4e9429ad13cd27ca14d68d0a04f3127dd940c8586058f03e7d2a0815a293e4903a4729a39590e588dbb03700371c1b9c06ee06e30481e44042e9d0b4885c04bfb49f442c302c7e457d274a4f952788535d264d0b1108aa161ece2608f08cb34479823180b7c08ef45d3a1a61172c8cf7068d0359c148c29ee93a88540054302a280a8c10114c33039dd1cf486e006e3836fc1bbe120790ff1e3b24d91cae9eff3e1785d5a32cd0d12868c468f21a281a340d1f06d5036cc1b3406544653a31c818dee14618e42efa118ca542118c05be0477a8bec597416c07cf416c07f7c4344246cbdf4072b26f94459429ad09e40a3647bf0a6b44f3078ec903c1c51265e483a1b7606e0072983998919437c988241bea186e04de4ca0195086dd2a4051b7606220398862e8625013a9277818ba8daca2ba06cb220593f58068a06a3035a80d907f0214d68fff245783fe81d6c0eef078f03c7c0f940f9607d981f681fcc0fe703fc03fc876340ffb64bea275c09e222bb0f3d0a6b47ff924580f3c8a2b1fc387e74457689da04ed91380887a44ee07e3a1ed10f5487e847eda6364162c08a702250649d0d308d32468d01a381b2606ba05d52175115ac856a42de0171815340ab3249d237391b9e86e846e93248c1b760dbe037001b881b740dda06f3037bc0e020e53039b01ce81cfe0dff038d01cf81c2c0e4b073901c40310831d22403a29f992c429ad08b08546053f815080a8818845cd6037691bb686ee46dd836f80dc00dfe071981cc40df007020384836fc1c160e5665b10dce46e7a1ba11b760dbe0370038e80e340e5e058522bd90c4c061c0c1d0a6b42eb228d891fa8c16060702f4d1ca68e564396236ec0dc00dc706e701bb81b8c14cd23e003ffc0a2826e10c6c8f9581f8e8b1639130fff24742341863a4873a473ba65f91b7606e006f9036fc1cac14cd0268b037c38ee11c003da23de90a2841120f55051491bb0a6b432d231fc82620caf44cfa1930142e41ba09a49baa09a30fff2270110f40fd08fdb42d9044e47c8414cd1d0e063640cb48fff223c28f580b7805d448ca122c5162c0fc75f0b044b928d28cf20345034b811de9c0402300231c1ef4993f032704a7815a48658466f22a680e708c7a114e859e834d01b60fc2d11d82478726623c84840245112294914e489f47d783ede41e4307c1fe720f20a380f9203e64811878381e381e4d204691368782078d01e463f4c29ad0bac865a5d8d121bd90fc483c45e78319c0c680cd7033603aec0ef40ffe434401830146c0caf4737a39c91b7606e006dd037680dd014cd058d1c99858f1c898535a17590cb485e606138185019b40cdb075981dd81fee86880306018b11634ceae14d685d6432d3215c90788614066d0336c1d66077605e383ced1fee8a2b1fc388aed0d100fc6458d0276813b60f6747a9a229e420c29ad0bac865a466b819b01d76077a02f203cfd1ffc8a2b1fc388aed0d100fca458d0276813b60f6b47aba229c189418cf5cd70f1607c781fc01fd51fa611e4865a6408a1470147c0a3f029003a680ed40782078381f040f840f8f07c98ec681f3cc8214306103d11e5e872a515da36f813b40702196c87ae8535a1a20902a8510051b03cbd7f0e22bb47c3a2c6813b63f891e8f44da07c521450887b0a3a8fd284a6078303c281e2c0f17078d913681e1ec440900b065a42d910a78535b1e8c8a98078843ca216c80d1005140c6c867007cac078642c511fcc1df4860c051b110523f94f72515dc42e40cb0862e462f249b918940c37077fb04483bf429ad8fa08b6e03ab03b980f1207d407d583f7c3cd686c846c9a1a281a34068906cb01a601ae61fdb0c9321f8114560a2e079bb1b5c7f7423c90cb4c78345b9816e816ee0eae077381e281f1c0faa03eb01fc48f3007e663dfa29da277429ad163447a307ebb15301fdec7a7034401e7114563f87115da276c13b407e143d421ec945388c370cc62229c181e06041d858e338535a3fbd0d10060c83cb040045d5b1e148f108ad642b523468156e055c034601b30fb3c100189c0c48d053b043dc8ec80ad642b531b590aa00d96440b21a28085006c80c9808eb869b8364c1b668abe0d70c1051ae7040045d5b1db5151e0548054903a780ed80f7f07d7046b415a486b8435d21a280d1c06d806990470c32488b1a08c73e0a8200b1ccd08280761076983bac1034081f028a476283462404915cd13801dbec4ee0c6c867007cac076e458f11d39131c439944ed827681d948766461b81128189408a719bf33218763a2ead1966c4ee20a5863640ee09d154c93a1a280d308d324699a369c1a34068e068f8364c0d740daf02ea215a98e6c45e31def0a6b4344049d20f2411e11966c65443a601e040f8007c8047b823ec19740cbe238f229d80a7840c48e4108ee4429a34b90d141a461e5ca28d8733471c4515c17ca36703e198e1e86894345034b80d7006c40364023bd175485c142ca0ad6a372823bd8df80f2e458f029ad3a2a992661cca1a288de889db06cb11bb81e8c87ce461b811280d10c00a14d69d15434503658324cc6f4637711b5c3e7435c91ae68d17068d036281b2666628dac8d73435d234680d1c0d9306d702ea9165419521a5c8d2f434c234c90d140d17068d01a381b2c0d8a06c981ae81754c6d60b83068886ab040045d5a2b590ad48550054f8205915742efa14d6c67f03e721a2082f88bab633e074558732868a04ed827680d440d7706bf836581e8c8f5b4fed8175134f607c442c811a99175c054e056b21ae90d1c0d320477223bd8d044696608802d18465285a2046d825ecaae42ead1ffe0bbe4c34235c90d748d170347035e81b3e0d320617823b911dec682234403e2d8572c0f44729a1ca91cac8dbb06df01b800e1c0e7b03a001bb81cef03ce08008b4605c708ca50ae00a9e42bd0a6b4519070107b7503101e5cc6744344a34598cb81cbe03450345c0d900d8e478d0bab4e8aa75840d140d9606d387f6c0ba8c65e45d7050b90d74868e0699036b811dc8ca7432a22d1817b6064a4505899385d5a58a85df42ead0d128d1e43450347c0d700d9a0a171d308535a2ead1966c5ce468301500150c0a8a02a301a200d0c0d0f0808a61980e748e77473d236ec0dc00dc706f9036fc1cac0ddf028a063648c228bba075901f601766065e07fb318680fc484784c93a74553ac20d324345055a488f0a3d6034701a680d600da70653a195116fe05d4435d0241d0ad48ad642e41162c32542c78391294cd079d2958113b609da07a9317fc7b341001175698d922ed917ed0e880784020202ec81e168b1e0e44a53340ef8c4ed522aa276c1df68c370225060d108a0cdfa17568cb360a59153c324e9d15434c234c91a66868a068d01a381a3e069a06d381b601b2606ba06d7817513f0a0b1a02b53177d194eb09c05f9833cc32543af81f96bcb47b390b1e672b0ae620f89062508008bab44a70253c0e88078404c981df183b8b5013313040045d5b13888aa845bd44a70253c0e88078403c60101017640f274517115001e16c0c389e7047845d5a32cd8b028eb203ec02ebc1766065c032f03fd91a140a2e0c6c8649d3a2a9d610697a1a611a648d3343450345c1a34068e068f81a680d600da706af035ac1b140d93035d036bc175485d442b522b59194e865442d082c9c0c94c58b03f12170581860491227f0f3a8200211e116fe0a9e20620241d102c8f3a446b81272280d153c8af88a2e0cf4a3afa062513b831b219274e8aa1a610d140d1a034d036580db00d931f2b02ea93f0a0b1a02de115a48a5abae61d7d04014479229ad131c416b6061ae96c088004410221022180818081e04858243808b0a29c053f815080a883aab1d1f454f22a5a1d101d643b1a1d7d078403ec0ec683ef428b9cc8c100117568514229f22538129e078c020202ec889ec0f0b60f88264e0b9514a489dc18d90c93a74550d30868a068d01a681b2c06d806c98f9583f0a452d44c7113de0b5d14a975cc0b1a89f139911f97040045d5a32cd175e0bb3032f03fd91a1415690b23111e131b20ca7432a2649d3a2aa3d6031d034bd0d1405d4468b81ac01b4e119406af035ac0ad48ad642d08192981880f3a61cca29bc14e444fe454f0205911b408520283227b84c9c10010aa49561041b8264d141427ce8172f55e163d13be15cc0b1e227781df148aac2aa04ed8efb99cf3501829c44e6820022ead08080bb203be23bf913b491561a0e06840539814f21c74194488a1137e891b136288e844d143c201f600fa4c48d028a04e94276408ef487b82ea908c8059447c144b4430611300899685140465447ca26123f391e7487e2451582a6c16f408ef50b39340a259c4b18449126485d5a145089528bba07e723ce9119408ef469721a280d1244ab873340c4895f0a2b224a079aa253b1234477d12818952c3b6479d2276c86ee3d4a0a28448e03cd23c38457689db029e01e9931b30bd2893a079a4515c47ca24d9125224742ead19668610030910ed90fc4853c351f0a76051581df01e669fc50fed9a7b8f11234b90d30868a068d01b601b2611c3326f04784697234bd0d140d17034d035fc0d84090742c8a2e687df23f380f348f0e7f0f0baa4c6ca3d6839630528df3c100511e48a6b44130110008820442044301d101d64040c040f0242c121c0ea66224a1830146c05140535a4e9427641a7b222a81d451d1e8b1e1d2d8116114fe054275511a7b05d521d450b780b1e453904014593110f1104c07440759111140e8c8a2b1fc382c69689c29ad0c180a362220074d621fc29d9d0e41d510a29052e825b052e080285d661e0a1528152c0a9702a601e100fb0040e02f102f288846860c0799228ac4576bf8704ed827680fa08b1a07a523d79319ec55688380f32451588aed7f0e09db0cde0f4a8535a28d887d80f4a428a440e832d233790b84eea21cde8e7246dd81b800e740e66759d065a5d0e1052c85228fa7458f016c821723e22462f2186887e08dbb06f5837c81cde0cb2432c231fc0cfc064e025c033790f70852204cfae75c1ebc89ce1d77b9ac832d239180e74133b19bd09ab0cde305643f8a05141d0e0100108f08cb361e103e9d0b6423d605d5217517c2c125b05bf851a543f2112e4483a1a2819ee0cf6058d034d90d388d2e1f112345c0d1c1c040477231280d2c0d5606a7823791ebc89a6042784e48fed943fa1648145087128d070342014e014e6053c21da8f8a18188248d1e75047845d5a1830871c8bb3079d30e650d128d16434621a281a2e0d1a069701ae04f1a0d6f035f034dc11de88ee42b521188120e849a0236024c824342aee08009d6104cb213294ae68d32434701ae80ad48ad6442922538659a1991257e06d843451d158c6c90d5086eac37720b2b0e010c180f3a0fe2be56a06203ce8829641e351eb07011175485d45f290d2e858f10d5605cc29ad85228ae6058f10d541e740f2a60a583cd986b4c0f44e8aa649d1cac868a0697a1a610dc00d17068d01bb81b140d930c420e69074328a7e744f0a6b51efa151014fc0522744f060c81870bab4659a263886344291457302c78864cc0f44c93a394d0e548e564697a1a611a648dbb06df01b801a2e0d1a0347037380e0406ee06fd835ac1b140d93035d0621009a80baa456b30ca50c200c2605d7819701ea4855242e0a276cd4648aed30bcba0665b30a6b5270a276c30bc8f5220a583d3947be8c4a04538151014fcc23e85e8c09903f122c68861a24e15f038276831080f665f2f83128114f0af281e899274395239590d308d3246df01b801a34068e071d838c81b2606ba02b9017510ad48ad642e302acc153c0582529a2312813b43d9a7f0e22bb458d0276885a2c0f44c93a394d0e548e56434c234c91b760dbe0370034680d1c0e33071d838c81b2606ba05d5217510ad48ad642de0171815660a9a216903d7d0ae408a7160d0c3733bf40b907afa229c7c0e3e5f0c42011611124f51608008bab44a70253c0f18417244c7028ac48c289db077db0aa983e2264e08b0889218c2b16b82d906518247810cb4c42039bd0e708e7246dd836f80dc0073a073f81cf81c3f03ca81323c2e17568cb36148a2eec0bbc0660033083adc1d740778077981e481f3407dc07ab21f910b1042922149a28ac13b618d984ab40c41e7d40c47fd105148517086b04338816a07b07c6823c2120606ac100108f0c27842040102408b408b603a101d801da40ed703ba03b6d0ec8858820bb903101d8c89db493904784659b09a916de05b8075501e240fa80fdf03f022e9d0b1006c860b2224485d5a32cd849c85dc05dd033181d5e0eb2077583c6c1f2607d807a921f890b104259443741718c6c903101e7489db0eb08649d132c8d32425601a384a688ef2080084784535b08dd10f4087b043f012040e820e87074b81d380ea08e8e42c4105e881aa8a360745a276c0a440957179c04d6a11101f400edc0f8607cf83c2c1e96878607c381d4483bc422842c302c3c6713050e82960fbf611183ccd13b68aee83d229ae842a851c03a603b4c0f020f0607bf81f001e8cc17b20be2263813b66e42840084006107a1e080f82058882b9420a454783a780ed80f0a82eb040042c4021b810d6086720ac82059094c074403b0c173820022ead83de84a604a70253c0e88076103c101e101df6858820f8905c913b6263e1a8cc1be0d49040045d5b079d0a900a9202c4251b8306028da087416203f8af95e146d040a146c74d614d6c0c4079b21e59146474d68188086e1e670400423c3073d08100409045b012000ee80778077b23428145c142132d70cb360dca19801d6e07fe4685028b8325e8daa436b236bd0d140d1a068f81a681b260d33312f068a068d01a680db00d933f91047860d9a12081d5e075e468514f48200305488344840a025301d100ec2078203c201e301e4e8efb4685028b88188077c44eda4ec820022ead83328548054903eed15a48d0a051718e285d5a32cd83128610061303ac81dd60f1b07c981f601fec8f524517103101e7489db5ed14180077b83e780fbc0ebe03ca105e07f1440c40f410d0a05170508431ca644681883cba8188ff9e10dc40c41d1740c433d3086e20620ec68437103103cc41e1081881df21d640eeb078d83e4c0fb040c41e751fc803e801db80f0c0f8703a890310799c10010ee2078903ea079ad0d90886b043392a284358219c102c8689434621a281a3406c8069b836ccfe441f500ee2078907ef81fd03cd696070fc14107827f0dc706e314cd820022ead152407d4235b0e662a13058602c402c3c69fae91e080098d90c92023b911dec121446d81a69102c868a041b01b2015a485a20ba905d6463f82598248c32be0a700a73053b014f0238692bf036c21b690d140d1f0697034e811dcc10b11df082e102d0a572088234b91a5e869843450345c1a340d8a06b38364c734829ee0a44e75e14ae4afe0a24046e11dd05b21fd9a44e606cc100108f09bb10db90907869721a610d140d1a034d22b182d93fb3824c0a6a858f315582c31c998933a16b80d1892bf468d014e01a6e8ae63c7672b60b64fff2192eec2a227c175a310808f24535a196981ce853e05338299819bc848c463d030d890e423c914d6865a4547214a014a4048c49c50cde8200a175909a284d244bf825f88e2d030dffbc32c90cb0860223f30400423c22038101e087a043d810f810fc087f024101d381d5e08060405023d811f440c1458d38a0858f0ce79d29c3a2d815c8b5a205c01d41816489db204c8e8e861bb02485bd02a6c15d48d7a468b835c856b41d41163c29580515abab83a93024d16ae05b20753a28ac813c22c5204b01d410b14aeb20db08db34345034680d9892be0a7809db0747302580ea08c37022502c7980142ead28921450396f040142eb2fff1181e060405e9a394d0e548e564396236ec1b7c06e006e38372c1b9c0dfe038701c441c660721039881c081c7606ee0719039dc1b8c40384573015c880d089da04ed81d211d1c9884058d041092ca004584b1ea1141e63d01850db08db34345034680d980b5f801911c305af82c683932988405158927108c0405105d53011d0b7819c6463d04f60155e167a175686c846c9a1a281a340d960352092b4099497ee177d0cb345d52175116fc05c60332216090b088b8f05598229c0ad49cb543a4225cca9f41d410b14400b05af832cd802211c3200f0316d53908616061b833c81d1c8664452506e611aa48d53468b834681ae406b6056b21549145692b61966861e0ce32312880120cdf03a422ea90cc885c1429701b1137d0271a0db08db34345034680d980a2b495f09db19650e8e85d5a1b211b26a4a2434503468175c06a2035501a901ae624ad5ffd8ad6858d3fb382f7029b80a221b41132514cd1ffa23149ff34100521481242094c218b11cdebfaa46dd81ce8266e89670983082b84370f3e84370f2e8200a17590cb4bfcd1fdb236ec1ca61298439c239cd1b7c06e2037b01c880e600df60269271f00be80c3b425c231e819dc04200211059e8200a196925b40c36032c24a611ca6872a472b236ec1b7c06e006f904b1d1c760e32073b813450860085b02b90337919fc2c2e1cde3fad463d0cb29f27bfa38200a20e8c1ec175917cc0be725a505d646f90397c964c175921708bd34739a18000dc40df609a304014479219697efabf7e1f1221470147c0520074b83b480f0407c107c783e4c1f343f8907c3afe381e5e94cd7d4d0a2b025202d7c10dcfe1e16befe1e186e044a33850bab42c40f7753f8a053c0c7287f6c177c854e32793ef90cb5065a5f9a0fbe4080285d64659a19697e6c3ec0428e03b480f040f8f07c983e68199e066a0797a3d1d13d605221f47a394d0e54be780caea36ec1b7c07ae44ab037381be40e33072f81cc41cde06f802760145009a28c5e4317232c925e289720300018580be8061e031b0205c107e0422061da1319115e8a07044b82bfc15e485bc1f9c234681aae0db306db8271d23860ce733dd0d5a06af92a58a6683cbcdddc26387df6843209038fc1c7dee3f284c2f2276c1e8e1ba30625062e85d5afc6c7e3285dc05dd03abc0ee80f930f2102d7c094807e242c422ca874b01290f2e4fc411d0c0ebf03c101e243c8404a4051582d7df134fb2c7e1a8e977d8104a40ddda1f0414560b5f1f14a2ca875581dc80f140f8e07d501fc41fd607a844ed8129014560b5f7c55065a5f7c219b9f604fbcd1f340f564f210276df1e4fbc51d2ef82a7ddc89db07a3be0a823c232cd7dc08906028e028e81476076803c083dfc0f901e420252021b8eab4fb791f26f82a7da68ebf03c101e243c840f0b4252028ac16be086e02c424619f658f8b1144e07c107c783d1d0948086e7c8d0400423c21024116c0ed20f2103b6d09480b5f04370162124e4100511e48a6b432d227ac7c588b6e05b982dd816ee0eab075701dc81dce078a07c703ea80fe20feb0669827987c9e3e6903ce253347d3692da0659219617cd68e534caea36ec096007310415a4ba0317410057d1e8e534caea36ec0e4207310737818b925e284220210059c8889a36ec0e6c3e8043700399818bc862e485c21ce11ce68dbe037101bd81becf8c20bac86fa0739013450cb090cb092601808328410051ca6995d46dd837381be407310737813450c5c92f144e7820fc457c70e923e047ce144e3e51453b814f013b607a8514e01f850b10086e7cb30dce46e9a36ec1b8e0e53039a104785af89b8431b21fdb0e8aa2ea90ba8868a28d304a404373e4886dd237191b760dc70398839bc0e5849267c8a07a845af97ad914e01f8516bef7761b9c86e846dd81b801ca60e7221970cb3433083adc0fc885880252021b816be95ca080288f2422001104457c1759299a04d2489292b78535a2798dddc93857bbaf87e0a700a73379d246142c40f0b8535a13c0e59c18b921720fa737470b0f5fe53ddd115da2c3c0b0cbfca1c548ab246df07128903be0a85d52175116fc48020dac19521bb472661b748dc646dd8371c0e28072c242d3df011673dfe1f038f7ace4cc37690ddc8ddf46dd81b801b8e0731072b039e8a84c36fd2766451e11e4bdf00deb222cd11648dbb04490227d8884100515bc92364217100286e721ba11b7606e006dd1bb486e72374d1b760dc706dd01ce80e68101152870401485908f28200a17590a940a960add0588448f0c4a1ed48f715114e19ec4380a1c091c0e8dbb06df0371c0e620718071f04c790ae4056c160f0400421a19a884eb8276c13b4cd62186ef6b2114e19ec4380a1c091b760dbe06e70376ccf0c32cd0d12868c4345034680d6406c40364036a81b6606544653a31b818e4066452fe833cc5d3c112809bc962c11670a6b42a00404526c0274a36b48d1a069b8439c7adcf5be0e68bb9d46e382298830cf4547a7684321eb40f50c1756865a466f21ce91cec8e77439e236ec1b7c06e00371067a41bfc070206df81bf831741207026a0f52865b23d7a45dd02ebc1ea48f3a59c48276c094894c27a9e8bab4c2f0f5d10bbc04a44b09040045d5af5b508080bb27a992e6c36c71a635545338912b02c13921ce93483ab70401432d210787a860cde4c3301ce91cee8dbb0370037ac1b7e082b422881161089409eb12d707fe079383fd80f5887a044ed8129067128aee1e7c0f2a43be3a1e982c89d2922ac100117568a9203cc2ce248d6c276c13b4c68e183e0f1a07d781fe81e768ff7428b01291cc8c10050bac865a5dd08af1d6e98101146e72373d0dd08dd346138185018540c2b02f002f1c1fee8dbb06df01b801b8e0dda0380838e81bfe071a072f01cd065b2150847b3a307978e20b07456b82afc52882bce0bac865a462f818d018d60cd603c883edc1fe605e102f203cfd1ffc85161e78af3d9186e3d020565bccd8200a36e91b7eb74c46dd81b80083c0dce06f5837f81bf62bcb12df0f575e68a276c1b7c0dcf79db3ce007aba276c79d83ccf578f0dce46dd837bc0e1036c607b5a14886d688401450da143910bc262a11e4844a0c5c262e9186e08a60453837fd1ed6988006df0276809188dcf1e6791d6837b0383de5c410c8094897b60802844a1e630af1d08b0842a020f082b86e72373d0dd08dd346dd836f80dc00dc7037e037fc1cbc07340cc523078ccbc1005096c896e421019de9e4ba317c0f220fb707f983ff909480a2e0200232cd75cc886b0433820590d12868c468f21a281a340d1f06d5036cc1b3406544653a31cc0c7018ef46438664832d2f14c791685711c50233791e140f1b03c901e5177428432763705d6432d2f17c7742101145e70309c0c280c2b07fbaaf1d6e980dce46e7a36ec1b7c0dda0380838e81bfe071a196c83d9d78e20b0742523c518200a23c9114c04510246220ad1234089304df02bcd1ea68aae027603f3d0a440a2a031d0d9a832a410c809483c58460f83ebc0ff43b1a1fef38a0478503c6c0f243b1a0f2904a6078d38a0832d2f12071408cde478503c6c0f2407945e1c3ba182eb21969179c0c1f06138185018560faf03fd01780178e0ff759d58316918343c3742193b1a84792af1d1b9c8dcf46dd836f81bb407010713038e80e6c0dff038901c6865b20f6745170f088091888931e080af382002100511e488a602c221730127e0aca464f83f69108e04301d72a645c10d607bc440b23238a1bc1005112609be02bd23d4d170c04ec02ac23f3d102e0aca459f014880c743b190ca904014479229ad0bacb4fd1d66a2a3c0a940a96054b81d381d3e0ed7076d01e100f800fab03ec01f701f7405e205e501f411e648f4a5de40ef0d1a0c06880808a1f790e748e76473d236ec1b7c0dc70719838ec1bbe04a405170eb941f4ebbd10246222980b982c1a11260af24579a16f0170c062803e921609274abd8614d68510051b01f790948eb9a14d6bb26452b029fc776e0f5e42760eee5ddc422c923ac61a614f4eeba0948eeb2189408a70583a38e91c768dbb06df037381bb6e81a14e60a76379d051402913b9584792ed1c0cb4bace466f21cc90c340dbe038d0578839d2ec8d1b760dce23ad08f24398a1cd11b760dc706ed0374c23ac123208f08cb3495f829ed6dc806b246b32359d0d68868a068b834681a3e069a035501b181b2c06d806a9036280d3006ca1da001f790c183b695db70199119be3b7505d3a1701427411e111e485c602e40241d12342c7f75bf0cb3465b02e3ddb2422cd2c561c6a19668fa75dac232d876c00ba7423c223bd273c8caa11e485c60a2fa2468582c8dbb03988b1fdd67411e1196686645da902e9d437c2e5a08f088f242de02dec0b8007d24483a16c8093010b91d6721ce91cf48dbb06e3838cc1bbe3a0215e5047845d5a32cd0ca88ca75d98019910ce00c6e05d3a2ef9191605fa05f782e59126e271e17568cb3465b0321c19e618f245d3a2f5817b60c72454b3b0043060ec6c3ef423c90e748e7a46dd8371c1b9c0ddf0c3488b28252028b9d73432cd1b5486d65b722d9a90d140d1a02970296c0d8c06d806c982e5872a419921b7660f2188e4f3e189408a70583a38ed1c7c8dbe06e3837e81c0ecb6a75aebafb439d236ec13d6ebbe0cb4bace43992399d1b7c06e2038d01c4075d03adf430d033bc2bc4385c0e1c0e330398831790c34052a444984c4c57943429cc8ce298714606544653a19101916e68611e4865a5d67233790e628dbb06ed0bd8160b429ad73583ace4398a399d1b7606e206ed01c41cd2c717c32d4100511e48a6b5d23a104410f40440022081108110c074203a201d301d3c0756075903ae81d76040c040f0242c121c075143a323a3d66fc3a5b022c2128814fe054202a20145074383aa843060e64475f417590cb48b9e0e3821cc50e648e6646dd836f80dc00dd7038081c100e100e26071d038fc1c8c0e53039d037581c1e0712038d0393c0e7c0e4b07390cb641d2484ec1cc883af974ee04f402910e3880e94ba64095c8337917a6aa65031e02bcd70fe8cb242ab019382da4196974d61c5c466f2311c74c805844583a11c8172e05921c5c0aca830d0e45015e6857a4ced0234c414c281a0cb48c4702c222c1d172e0cfe0565223980982287a1b9c8dd346dd8371c1ca6073a039a0d4048f147208299a3a4b46dd837380e621c8949a811e286ed01ce8391299a523c50a6b5cc683ce81e5c0f3f076303b1c1e7c0e8b079b81e601e548f3343be01450743c85440545029f80a443a274685014e00a780a7a08e1a1e81257e06d8451901a2838e21e5a14d6b9d9025203cad732204ec1c7101e8114641e5a09483a19429c029cc0a786f3a14d6b99103d021a2052b030280c420af1d73623a01452b01488740c0f2b4276029ed257e06b251ea0d678479229ad114e0a66616b0893091908f24535a2a390a4239d90795a13b073e0ad8516e72293c149c0c0f024626718546e88a65fe704014479229ad71c407965ceb2294c091888a6022c2112030da8857042b04d351b7607310e38218104f8ca9af472ba4fe427a43128114ec23e09d8e38a080288f2432d2e70d0e628dbb06eb81c100e10073a18202c0e909e80cde424202e5c19fc050e442b08e68e3821810181e27c64ce30a8dd0e548e5754e42bd9c1b7c06e20326062300df007090383060acbb441c41536a86e203020399ce38429ad0e748e7a46dd8371c0e1c0ddf0c420a8e8525014900b82687e17568cb34c88a2f6818dc0664436c236c90d140d17069701ae00da808ee4569a2d1c325432cd715695692a6f063870a5040144792e2b508b408bb022f022f8117e074103b083b4c0ed80ee6077583bcc0ef4081a040f824280edc8eca428a029ad71623970451b014601deeb3b01d9f0a6b42520e5850a8006880808a3bdd1cec8dbe0384855a4194eb087064301438767ce5050c180c0b1a80a3bdd1ca6872a472b236ec1b7c06e0073d81c241cee391c72a305c0174f0a6b432d2337954ca1569184381951194e8ecf431b018e8190c0edf4287217080a7c19e20bac865a4e38253080e62873247332399d1b760dbe037001b881bde07080713038e81c8c0e53039d039fc0dec0e0f038601c881c960e7203880e4441deeb91605e9ae47019bcb509431b018e871c63b7e14d6956918438329d1d9e8c86722b0bee715705320a1d0a6b430d2e688d231a3d82eb2e3100a44390545df812e027fa099f43b32130409d838e21d9f05d64659a1969173c0bd346190e38419bc8cdf031e0e1fd1964b8e3076fa16d11194064e05a702d3c11de8ecf469721a610d140d1a036c0359c0cc88a5a053da13b00ecc8c4a04538b0a82e127d9852bb5088535a196919940c4702950e34519fe0c97067f01930151cb6c6056501318161488ae6a1d0a6b42eb22e7870fe865845f5818f8133e85b44a9902e5c098c8a670d0505d6432d2717171760cde5c5c02f4d12cc0c7e0a050a6b4527831ec280c2e78192c387f463f816d1158c0b9716ad05380539814f014f46f3a6e80b89a71410bab5370855a4177c8c730ca90daf5c50a347c699c11b8613823ba37626dfa68ca33ab1a80854250e74962f689105d6432d2317c18ce06340635031ac0eb80ef203c881f301f6e0fea07f9817840bc80ccb033403f291eaeb3ab1c378e1f870f285101c3f828b87ff4e1c4535c29ad1a0c0d0a07ff228d9c38429ad70e88a36028c0cec47ff429ad70d00ffe434401830657c39bd1ce48dbb0370036e81bb406e8672b06511c27a2958094826e10535a2ead196685220ab48329d0ca8b087031c031cc0f7c8bbe42980321c1ed6866442761b47863981991190e2efa6f44b7f81c010d7bc6e9838454251062111bb68dbe6f3104014479229ad578e8dce46e7a1ba11ba48dbb06df01b800dc40dda06f3037bc0e100e26071d039180e5036c6037881bd81c1e0e4b038803dad151c84ec062b018a02214b816025c21488102e044802100e070091888a66d5b091a0497ad9a8170c0654431d0fd38200a23c9173c04b20cef246e8386c082b43df2114410bc0a5705852e010091885ce4467816d82d5411e10930dbb610e614cd46dd21b791b760dbe0252037ac1c1c07096e1908f24535a14840a840a861bdea2938096437d24a66a1338132e06de46dfa18b91b7c06e002520187818940709037703dad1436048c427601ef909300a57184e0db9014f688ee4653a1ac911b40a0b034530308200a23c96e982bc74415a373908a20dbb06ed037980e10048c5b72812601fbc84a40dbf0329d191c07be42600a1b9bd38dd30578e8dce46e7a37491b760dbe037101c206d8c070c039101c401ed6852a4276024686ed0366a050d8c21c3df421cc299a84b846dd236ec6f5c29ad6eb2852102a102a186f1c94cd436f236f8094807090ab48329d610e065443df218e018e6050e5b8819118479229ad6bde04d244cf2dd30578e8c4f06e72373d1ba48dbb06df01b881bb40de606f781c201c4c0e3a1b6301c300e44071007b5a13b06ed08a4e0246222986d5a84c01b7281ef91fbc8a5706470db90653c100511e4852a448d04c4c1254366a1843819510f7c863a026003f4d10568aae16770a6b5ba28d7bc09a48c561ba882a396a84af1e175684a20c422376d1b7cdc6e1b748dbf46dd81b801b9c06ee0c422bc785d5a53350dbc8dbe0252371b8535a2ead0bac865a5a2aa317c18ce06340635031ac0eb80ef203c881f301f6e0fea07f9817840bc80ccb033403f291eaeb3ab1b4ca34180a800a8a02a301a201ffcb7054a66a1b791b7c04a4051701c244dc215690653ac21c0ca887be431c031cc0a1c8bbe42350321c236291fa11dd0997025c2286c33bc87be42300c270477cd7bc578e8dce46e7a1ba11b760dbe0370036e81bb40de606f781c201c4c0e3a038d01c881c9e0e4b1b62adb181ed684ec1b7033b39b7283f79191c0ca746d52db910d14052425a70470219b06d65b3523468128e481212e404cc062d218786db48a2a6daf08f2424622299b6b41489b544100511e48b9e0246212606c9204c64415a1439089004200211011c416d60af6459d0b8a862536bd84cf2134918a6052205150daf109d80f6b4453988784792daa0091888a60c4383dad6d5a84c003df2295c610eb07f036b2439c1a34481211e484c64287211c4127ec1060802891a0449862301ed6b66a032a2c21c0c7407be47e9a1300170c082b45570af68535a316d18bc861e0625018301ed68ffe4276034286b4e368b4288014619d8c100511e48a6b5b17a14840a84053e1b1d8d7bc133c897215e3a37391b9e8dbb06df036e81bb4071a1b31224681126092e057b228a86cd406545843818e80f7c8fd3426002ab8415c11e11b5486d64345034680d340d67087390b484792123108028b9e024c0229811648dce46e7a36ec1b7c0dba06f30383c0e18071a0727814a90a04b6490415a112008d0042105c50af68200a211c0980085e03df2128514ae0a2602e60c0c11fbc868a0647036a8653c5335133406de46df01290145c0709050d81ef914ae309c095f9c048535ad851299a8dba46dfa36ec0dc004a4051701c380ddc18840547214884dc21569052b01951194e8a7b431c031cc0d6498ef43450321c0db046c6080288f24535ad7bc133cb5f342420224c129611d646e72373d1ba48dbb06df01b881b740e1a037881c680e200a8e4535228a80980082b5afb82bd9084224be170c0fd3431d01291a84c100511e4b5c614a535e886f921be91b7606e006dd037680dd07266080288f244b90d75c09188dda4377236ec0dc00dce06df822c9105684a20260028a86a081efa08028a6b424c025286a8aa94e452b014c41b9c87be46dd828981b74082b44238c0c1286ac21e080288f24535a205c089035b30457a37390dd08dbb0370037681bde06fa0c4201231133cb545429884c6847922e7815fe08a60246237691b760e33072702bcd0af48aae17150401447922558133604cc02670d60d15fe045104530d64c6a70048c46ed21bb91b7606e00719836fc6a0620ae080288f24535a15086b10048c46ed236ec1b9c294e441f88b384792224c23ac892e0ff58dcf8200a29ad6ab68542029f022c91b9c8dcf46e9236ec1b7c06e206dd037281bb40de6038401bd80e18071a03880286c0f7c8a261ab2a224c26260a4e09ac2108825c4100511e4852a4246212c8105684a4184e023b908d4ceb60802b5381aa08d5150944188446ed2376d1b760dbe0517037381bd60e0e0384822bd1436083f03df212e1613819cd33bd0a6b445922a3926b2374a11e48a6b453f822c91b9c8dbb06ed012310a62ceca080288f24535a12101126094b08eb237391b9e8dd246dd836f80dc40e1a037881bd81c1e0712038d01c40151c8a6a45038d4590840092f45c30148814540fd3431d019511b5492a91b5708f2425c26779125608cf105313588719ad3ac38d4647869feb50107332478c268c55a432a429ed257e0d67490d9c048ab4b087841f81088579c17591816ce7e18b48c0b31a904014479229ad69d0882602200110408840ebb03a8a1d19186e34d3022c21508137c8dfe46ffa36ec1b7c07326885040144792d1e10828045a022f022f80e820761076981db01dcc0eeb077981de81034076e4763a30dc089434ce46e72374d1b760dc7039a34428535ad2511b7606fc03840394c0e740e7f1a21240440e648e6646df01b801bfe071a0735839c8696689aa445381161115e8a7f02a105fcd132e62ea14d6865a4932026f909bc8cde42a0815080a7c05260258811611166aa3742670265c143404a4028a03b3d2ad2349b077ba3429843ca981192c349718190af3886023258166632be14d68dfe0388838cc0e62348919bf01161115e8c5e42a1342782eb2229c68fa0c5b462f217f015fe06090579a6631546e85c20ab1101159c021cf1135486e20dfd0a6b42eb2d179186e0c330799a3f280fa033ab1a3282f4d181619a342a002a18151405460808a6199a244394d1cac872c46dd81b801b8e0dce68950a6b5a2c83cfc1e64300f1e67343f422503f280fa033ab1a21236ec1b9c344808088ce8d1cac872c43700371c0ddc0dc667490e77473d21b801b8e0dbf06efb3a4872981ce82022ce8e08028a6b42eb2d0990a940fba03e82675133408e33438d21c711b760dbe06e3837680e740dcf039901c00310815294459a2948099c62ea6756341b07e50ce5018b68c5e59d1a31281ca6b3c606ddb3ce8535ace7867e28540054302a280a8c340b44538312826c484584c5c2373909980dbb411918801a02236ec1b9c33ce022c211459ff436e80df814cd04d5072252c5826fa67ec8dba46dfa36ec0dc00dce06ff037eccc9c1005299a082b4258065c8269410050bac865a462da317967468c4a03060317c0c680c6b03ae03bc80f2207cc07db83fa81fe60ffe46850cf186790845119e7236ec1b740dda037e05334105689aa0e44a12c01b9e91f609bd0dce06ff022cd099c14cd4cbc04de99e1a58bc22c429ad0a84188031090a6b46dd037680df807080a66826a839128dcf46df037fc137c84de42a0814f809980a1b051501ef9610eb07f087395698218a1600250c1cc50e688dbb06e3836e81bb40dd30a669c9982eb2316d18bc85fc03048bd38729a39590e588dbb03700371c1b9c06ee06e305334e44c29ad0a800a8605450151820229866073ba22cd0dc00dbf299b098e182d2275c14ee053c029d0276c13b4307166fb0a6b45431982982f8a6b99ac0cdd166eeb37107a381ea19a3c3ffc1f2c0fe7668f0f6703d701ec9999423c90cb48c4a19b18cd1d16e605ba05bb81f85186e08a70cc62161123ea38ce11e4865a451f028fc0a400f8742250229c186e04ea59a409be8200a17591ffe095204a9812a81e3e878643bf23bfd089408a7061b8312809bc89d349a50dfe8535a17590cb48fff19992185018560eb303bb03fc9178e0fc647b3a3d4d089408a70c678b9ad08b0854019840dce8200a29ad1ffe3319198223bbd0ef4081a040f81db91d9487664225030dc114e0c4a182f8316d1ccc873443700371c0dcc0dd3021e08af8200a23c914d68fff0220811081d6c8751474923a3d18940c3719830316d5cd68731453f836ec0e0213aa14d68a86332d0a6b47ff8cbed0e9c075a43ae01d411d1cb0630e910a6b47ff8ca590a8c0a7f02a10151031088dda46eda1bb91bbc8ddf46dd836f80dc006e206e3837381bfc0e33039881be00e04070906df8382c1cac06fe073d0cb600f5487a1426a0229ccf0417591ffe32d242f203fe9319e3dae0bacb2c7596501f401ebe914f4453831298c3c1128186e19a060490bab47ff81ff01ddc0f1e03e503ecc0fb40fe607e3a1ed1089408a70457acabc13ac933204b90c76413168bee0b2309b8427a62efa08028bab42eb219691ffe0c4e03130337917a68c3a02f50afb0137c89bf4c1a213d013940956042b059184dc20a1a05df23de90978264e080288f24535a19691ffe31d003fe03fe81ddc0f1e03e503ecc0fb40fe607e3a1ea90f68844a0453811611b9c8dcf4374237491b760dbe037001b881b740dda06f3037bc0e020e3a072981cd80e740e7f0378837fc0e24071a039f038581c960e7203880c84464b0853e05330299c09188cde42e2030e80cf08af64497a26fd166c0422414d04014479229ad0bac865a45cf0c8dd189c0626066f22f4d14a40c3a15f602a39137e896a05f5817d80be4082b433c22bcd0b8805c202bf01231094288df023801940146e85b4195d0a6b42eb23ffc13ac8972191403fed63c60f7a58eca261c0a820bd342f506098c88c175964403214430e02f4d2c8c0bee09e999118200a23c914d6865a42940294809188cde551222e6c54b8085e279309bf44ab059184c9c29ad0bac865a47ff81500150c31d207fdac7b413ac897218ec83de963f4099344ab026fd1874061c066f22f4d19f60c0616150cb346a3235290d14068e036c036b80ca88ca74645019180cc88c6e34d705d6432d233e80c4c0cde45e9a30e80ce809bf42fb0af6847923ffc613830b344772246808d4046e0246243347edc10050bac898604c3820ad17a6861c33930a6b55f9065a8535a1759637485e102f203f291eae8f6b4225030dc114e0c4a022c2b9ad0dd08dd3434401b801b8e0e5e039a0307862d429ad6346891a18d4a1500150c0a8a0c330c6b81e9687a14449988c84490c36108b08c3704538f5f98d2ac5541db607e062730f4f03b231398200a23c914d6b15318c683d281e9687a1445383128611e8a6602462376926e48dbb06e58373808b088b242240215c21e4c5540fa00f5f445383128630ac5e2318485fe13ad08f24535a196914cc0a670246237691bbe8dbb06e381cc41cf4134e18b705d658b5a37391ba68dbb06e381c041ca6073a039a02759318485fe20b90401422c222c91074186d442b84d692fe68702461b036f85ea287180ae504014535ac3c408b088b2441d061b510ae30f426b50401586e05d68200a23c914d68540054302a2820229866039d239d91cf48dbb06df0371c1b96070206ef81231114c04584459220e80878935a07afa11283d0c29ad61c407e407cf83c2c0fa00f8607a5a3d7d114e0c4a188e21500150c0a8a03440404530cc0fcb473b211611164b0b306df0223c1ee487020c36a26184eb423c914d6b0fb07e5ac43c08b0888f04490c3f562108dbb053303768246437391ba68dbb06e38394c0e68293d31850401587ea36ec1b7407010717838e8105689d642b9010c0583c1cc4527a62961756a6e10ab48195118e6063a0ae00bbe8bf9a1c0509b869e614d68dce46e92374d30cc8dbb03710371c14a40dda038081ce80e20073409e395298200a175961a8844a061b8c36060f0af3742a502a5d609429ad0a800a86054530098535a3d280f428f5607a301e901df608a706250c2fd0a800a8605450404531189866073b2112011648dbe09b5986d8479229ad611e8530053301e89616607ac58140a5600918889308b10400423c2c27011dc88ef42370236811ae0907434d234d91a6e868a068b834681b540d6f03460329d102c8646050582aecaae432cd1a5c8d3343450347c0db00daf032a2329d191406460332231b8c88c6231316c988746dd837380e620c5b430d2f5f85d5a32cd0ca88ca74639818e019140646369f0bab434d234dd0d140d1a06d501b31829410050bacaf3742a502a5c081c05e259790a6b47ff8307c1d640eeb078d83e4c0fb007f103fc23fcc0fc48f5247b321128186e3002445381500150c0a8a02a30619822c41291821410011756894f03c081e2426cc937e21cf06544653a31cc0c8c2efa175690e7434d234dd0d140d1a06a301b3036b404ca45df225d83d0c28ad811c2b28585423c90cb48dda039d0c0e9544012320cb4873a073f833790c986a2a08f0b02a1967302d08f10aff057f0682869381aa81136271e0d340d3e049d090785c78172089543769522a8dbb03021c78822530028200229ad17568fff17f922a3c0a900a92074f01db01e1407c107d503ebc1f668fb707cfa27985ff22ff842250c0090a800a8605450151820229866039d222cd08b08dbb022898348535abcdd0a84188446ed262011b760c4a03988c5b861b82b4d1aec8d1f06a584d044cb4bd9c22c429ad17568cb347ff8bbd917740c1f030801844184c0662066303abc1d640774077583c6c1f2607d803f881fe11fe607e244f30be690a8c0a7f02a10151031088dda46eda1bb91b760dbe037001b901b9c0dfe039881c241b7e0e560e382bed85f86844a5f6f04014457abee830da885717dd85fcc3100bede186ebda60802841e0c5d0bce87a9410050bac8897045381144115c045607b3220ad082c2f3f4345034b81a8c08ef4477226590994846002350255812e40973042323ddd0be20a1e45fd0bd38200a29ad5ed48d0602a002a18151406880808a61981fec873a473b239dd1cf48dbb06df01b801b8e0dfe06f381c241b7e0ddf0e4cabdf108a2186d420f062e97b4c100511e4845842240224c30da848c442b82158343c849802e601fb136fc0ca7464303238143c3dde5e6e0f524df8a1bf82240224c15dc294e44558bd44c36c17185d3c2e6c246410050bac8448044982bb8529c88ab17a8820ad0dbc914746df02fec1c762c1e080288f24535a1969085808560583a38ed0e3c8dbe03710376c1cec0dea0246233791736053409430400434481aa8102c84ba09c5131910dfa6a1c4cb41759186e044a17848bc9c5cd68458507b2188818940dce46e7aaa851b760dbe02f9203d82eb2229c114c2f150e382316d0c440aff1550a17c40be40af34719a1c711b760dc7037e01c00b1f423c914d687314399236ec1b7c0dda037e037fc091889aa029409be8200a23c914d6a95816a101161116688a702288229830da841e0c5d213790a5009aa424621bf90dc4377a08f08a6b42eb232cd1ffe2eba428e028e81476051e074b01d300ed00ed303c083c180f800f8e07c901f291f2e07cc047b823ec19740cbe07c3278f513cc1e3703e721a2052b0060414830303c522a0bd34c42072651ca68dbb07198bb101e8c8c3702250647908b0845133390fff0dad234681a4c0d5303680b81809ac84d844ad0c2e8200211e114d68fff172aa102008b408b6024001d080ec00ed2076b81dc81dd40eee43bc03bc81db689e61747215180a84188446ed21bb91b7606e00477a37f80e620e560697234c938e0868a034701b601a9411c304cb225583174295934230a6b573ca34180a800a86054501a2020229866077b239dd1cf486e006e38684536800dbf06ef830dc1dbcaada39332e67077b2342836802a8e0765a229c18942e6b03b22255c554409964da5a5a1861b81128334c316e149e65ce52b008ef4697234c90d14068e06cb03528132c84ca45d5a4de412ae0bbe43b2225d8089419d51d970401423c223c914d68cb347ff8b4351a0c0d070342034280a700a7302e88b72516dc0b72075501d581dcc0789078b03e3c1f5607f007f321fd01fd4047c023f01f811fdc89e614ac0b804520c29150c42072655c468c3702250b50808b084510453061b50918841e029409bf820022ead1ffe0f4f49a186d691a340d260695035381aa60d57036801b485c0c104a426b230b9134e8bae09bca2f58187c0d4a4955a41490d1c089b4425a5ee8200a221c088c8458420b29488200a1759177e06220302071c1228e07314399239991cce8dbb06df01b800dc40dda06f781c101cb4073a073f81bc41c1e071a0735839c80e2018840e4caa4f01056845102b20215c08b0a0f60cf58423c180e889309a1862a40f748fd6464301ec512e6046e04c7a2d2d2228351a0bac9c7056d921cc518644f6a14d68bab4659a3ffc389c2d3a462f818c018cc0eb7075d03bcc0f240f9a03ee03fac0ff407fc43ff21f9113cc295816aa2d568200a29ad0bac865a4e3826e800e6287324733236ec1b7c06e006f301c101c4c0e3a0729837581c1e0712038d01cf81ce40bd3463f032bd5b1e0a8e552d8afc119fe0500552101080337a234e11e48a6b432d214f8149e0a4e151a0337909188cfe46b904014535a17590cb48bbf0311018100c5c91470e2e21cc50e648e664733a36ec1b7c06e00371037681bde0704071d039680e740e7f037881bd81c1e071a0735839c80e2018840e4caa4f01056896e02288159010ae0b0a4cf587238180e89ea067f041b428044d082c8c265a186e044a118c223281fa4ad4643110181018b699b60a6581cc51166913155b52906148a872253108ab6a1bfc8dff46dd836f81ca6073213e32188862dc100108f08a6b47ff8470d24f812bf036c236cd0d140d1a069701b30132c84ca44b90b43d10f4087b043f01d041d0e0e9703a703aac0eb0075a43ae01d410ebc89e614ac023b956b82915158626210186e2af31d1d040142090209852de3afa08009e3927a504014479229ad0bac8fff166ca129812a404aa074383a280ec40f07078b03c5c0f1c0f1f43c903c980f0c89e6166d21a202f5a077e461b8112809bc8dfe46ffa1c011b760dbe06e3837680e740dcf039901c7031081529422c2316d114c0aff0246217102bd41991120e8cdf048d052a92f687948200a29ad0bac8fff160221528152c0a9703a703a7c1db4078403e103eac0fac0fb203ed21f701f74040e02f102f280fa089e61609a1a2059522cbc0bd68f4a8535a30dc08940af34719a1c691c6c871c46dd836f80dc00dc7039d01cc81bdc07000a94a25bc14a426fe14d6865a428d0b0481e949b5a468d034dc0d3c06a006a70354c1ace0d8f06c9836cc1b6e2be845930b1e10a84188444a5837691bb68ddf46dd836f81b8e06ea0719839381c760e7a046986d4918f619da066f22bc9188e0456160f0e76473d236f81b8e0e3b06ef861a458341969587c2c5546dd837681c74073a163382e9d0b8c183c42c12229c188e0f5e466f2337d5ff411e111e48cb3432d216f00b7c0b7b0483a199109300cf20246233791126061a151d22bd926a839fa08f088f24535a32cd0cb4870e071982a3914ac0a7b4525014900cc889074679012600b940ba742de02bc90af08893030d136c8200211e114d68cb345cf01484149c0a4f053daaf14120e85be05d3a171819ee066445cb2afe8582c8dbb07198393833e88b8a030b02bc923de8887026c21249134e8b2b0db1a35191a96868a068f81a241aec2621102d08f246ed061a4c1e497b43ef430dc08940af34719a1c690e388dbb06df0371c1bb406fc06e781c003108af2e1ffe2bc003fe01d681e3c0fe657d30cb3433221729487c148853dc11e1174e85c805c78241d245408cb0222049286870342c66f429ad151c8501428509ea8535a11280a4caf2257a8040045d5aa6452c8c0bae02652265912f40bf604ad820590d128d1b434501a380d5c0d6a035c0356c2b0c2b4e175688ca14c8a591811de8bae0265234b90d14788614d6844a029319d7825a09bf8459a11214a7411e112660936024e0989c5d3c100108f08a6b553d2203810f4087b021f021f809040741074b83aac0eb00eb703ae01d4113cc2aca43440a5600802865a55b721858186e0c32030d03a39338c2b834302071c1228e07314399239991cce8dbb06df01b800dc40dda06f781c101cb4073a073f81bc41c1e071a0735839c80e2018840e4ca337952780c960415a15909b5432cd54caa91506790621056ec2af346a32351d0d140d17036c035495b7c32cd1b2c86cc4345034680d500db30d2f84d8959c21a281a5c0d460477a23b90994899644b90ad70522a29060c420726556bc09571d1d2ada046507528200a1759177e06220302018b9228e07314399239991cce8dbb06df01b800dc40dda06f781c101cb4073a073f81bc41c1e071a0735839c80e2018840e4caa4f0105685640cf58423c1d26846e1d4f040142eb21aa81b2c2b0c45df818880c08062e48a381cc50e648e664733a36ec1b7c06e00371037681bde0704072d01ce81cfe06f1070781c681cd60e720388062103932a93c0415a159010ae042a0cf58116141ec0e934449862a420761d2211e48a6b45d5a1759522a29060c420726555deaaf202652abcc1d1c844a022c2229c08a208a603a42123112ec052805df258d10bd44f6a1356ab9a1a94868e06991e2283a92ab681d1caae646a3a345c1aa40957029104d685d5a1329132c895a05df225d8097807484749a3128114e18b54ef504014479229ad089404584228822981056848c4557020ec170c05280cc6a2bd926a81bca14d68bab43af26d0055548a860343040450e748dbb06ff0aab45566868a06cb0aae42c042efa4bb82aa204cb23a3912ac044a137f0d2e06a3036a811de899644f90654861b8a995554a3a3a553c8c37061903a3955428bee1551069acb4b49770dbfc175917a6982a38f52a8e03a423128114e0c5b4398a1cd11b760dc706ed0374c31080458422401128112662a65518a5dc26f30bab4659a6d2c4b4204ca44cb225d8177c93d206cb2365d0d140d1706d50195109f006380dca0664823c232cd54d48b6f02dc01e24174e86c846c9a1a281a340689034c01a900994a573132d0a6b53a5219440d1011e4542f05d6432d230c80c344d7a123655fe0cb48cde432103258657c2e6c921c1969173c0c0f0619071c1374007314399239991b760dbe037001c100e7c0e4b0739027a909e88c7e0e2e232bd0c98064e066f265cc2da423c9543e8c7e04670233c0928092b14c90500830d031ec0b8819e2338c688219fc2c2a0ca032be080288f24535a1969149c0a4f063f0123119bc8caf424f024fc188e0c9705852217c565419691bcc073a0250a2e6c66f417590e62873246dd836f81ca60e0f0cf68bd38200a23c914d6a96f14a9a1178117c0489024501d840eec0ef303bd02068103e076e54ac0a684532629b514ff228c853228ecf425e271e94fb022cd1164844a045383b290ecc964636c70a6b42eb2a70d14ac053e14f101161114e076654f189f1917a687314399230c853ba0dbb06df080ec7654a6e8729c112811560eca54eb0a5483b342ead0bd4127f4291025d814f69e3e177d0a6b46250299c0a6029c84607871c10e628dbb06f781bf00e02098b026a19ec82eb2196917a69a2049aa8e568535a2a390a4229b846250229c08b0844a0c43a36ec1b9610f20ecca9af14d20ecf838721c411b7606e207298399d3e34a69d1b7c072a13e321cc51b760def038429a5837c01c243056286a14ae0973093e04ca8535a29fc0a88298e0e3821cc51ccc8dbb0370037bc0e1006e6021e0a60917dca646414c2bda17569646137093ca82eb21810181e0bd34729a1ca91b760dbe06e581be00e12043c14be822bd08940eca4b231696844b8229c0ecc898a050d03b3d14ae09730265235190d140689034d06240934c100511e48440022082458122e0eb3075d81030103c075154ac022bd08788dcb4373236ec0dc00e53039d03998229e86044f8d0dd3548da371c0c08073438e1277851ef1b634291127c8292016f82494100511e491d6045921144114c42ca08a220ae116488b3422881120415c41710c5c8e53483d036ec1b9c72660c08668e080288f24535a1969102e0448020f020f8107604584453822980918a04b066f232585248068242c082bf8180e8af24262228c8989c29ad0a7c0a7e0299024bd195e89ea05c3027fc321437391ba68dbb06e38394c0e689f1a1bb486ee46dd81b800e620e564f8d04784659a6d69371e0d1a0332234dc1ace052e368d05d646e32451d1b8e0c0f227905d646dd237191b760dc7039881cb017a68c0f06190c5e820022ead19668fff14430a311080427020265226590834095e041b812b0106408ef4697234bd0d308d3243450345c1a34068e069381a880d4c06aa0358035b80da20d3b06c981ae8134c0ba74569a898017ec1911455da18c40c640c66065d89031187c0492429b02718393425ee0800847845d5a32cd514408164344a34590d18868a068b834681a5c0d460359035a80d7006c806c7034dc11de88ee44cb22e9d0934090744630123814f68cf705cb2168815a685ee0aa50a6b45d5a211c4f1a868a06cb059180994a88704b9025e80974097705df23da91f340feb03fd01f911ef68c4a0453814c02fe6a79c461b84dc8c424a1ec5d5c2ead0b78284d45d70a18450f0a78d434501a240d34279e0265226590bdc77960800847845d5a20590d128d16434621a281a2e0d1a0697035180d700d6f069b823bd11dc8996448f017b8120e8ad342360abb8200211e10804095e02a8826591a8c8d4746a529f3d0d140d17034701a681adc0690069902aed4cba18f311dd04004200a11e111e48bab42eb232cd4f868402020b09f6118be06300318818c818cc0f9a07f581fe80fc8a2ff07e92a0590c080c0f05e9a394d1cac872c46dd81b801b8e0dce0377037183108082b4228811610894089307ab212310958049804cb235191a8ea7cf43450345c0acc069a034809974483c100511e49e3b0e38220ad0e62873247332399d0e68845106dd836f80dc006e206e3883d81bb406fc038081c201c7e0e53072d01c880dcc071006e983d5909a818840e4ca11610958179702160215c112619ec024623da94fcc0f7b44b98295c131e8a0e4e1d8d468535a175914641fe90cf5814c41434859205e9a4d35151c89fa04fd8155859dc100117569911538f22fd84f9e0996441b81068f0bc10011a948d4b43470347c1a640d760477a20d8569c175938e08c0f17a726e113e001f913de49ef11f340feb03fd27b385d5a2ef94de0a6c644bd01a28099498780344a79e8535a2ead0bb42789442389e350d140689034d09e7809948972025d09e711ed48a7f0c4223128114e17f3461b937286a521a38b204100514d68972025d025dc1ed48f7b46250229c0a6017f344eb230dc0e049a6e4ef50400469703518271623ba080088164344a34590d18868a068b834681a5c0d6a035c035bc1a6e08ef53a788ee8535a14c0c464100108f08bab4659a3ffc129e04a803c802ed826cc8d464352235290d140d1a034701a680d5406d106d38364c1a6408ef447729d4d173e091e0483a11b012660932046b8324c389c84e00673030fccfc411e1174e849a02310907823c22478120e846c055da6e4820022ead1966a72444a781e400808080b05d902ed826cc8f2746a32351d0d488d4a46a5a6d000d140d17068d01a381a3e0d6e036c035ac1b260dae06bb015480ca88ca74569a2aed0c8805a10332219c05d3c96104cee26f4138ea644512f4164609950400423c22ead3222a704040b21a250d18868a068d034b81a8c0d6a035c01b201a6e08ef447721329174e849a05fb0241d15a688c60aa5270204ad8996823c235190d488d4a4345034680d1c069a06c9834c8174e88ef4477211848ab49ad14dc6191144ad81001175688164344a1a281a5c0d4606b501ae011de84ca45fb08130569c100108049b621b2c86cc46cd21a281a340d1f0697034dc1a3c547a1756a6c6434501a240d340d9605df225e809948d4746a52352d1a2e068e068f835ac1a640d7630f3040045d5a35181ad406b80265225e8109e042612bb22ef91b2e86cc468b834681a7e0d3706d9a627820022ead4d40840204cb235191a8e8d4a46a5a1a281a2e068e068f81a240d340d9606b5834c81aec1879177d0400423c22ead1966899646a32351d0d488d4a46a5a1a281a2e0d1a03470347c0d12069a06cb01b600d200d8a06b3834c81aec081645df29a0119cc05c0053da241d126623ba0800a67d441b08ef85d5a2b4d4cba0bf302fc06b1c2e0c100117568bae0257026591a8c8d4746a52352d0d140d1703470347c0d12069a0348036281a640d76131d8993d102ca65a02a889974273c170608f0891e0248041c825701001132c8d4646a3a1a281a2e068906cd820590aa298720800a63c434501a241adc081644af01544132c8ad343522352915768d1a03470364c1a640ba742d108ee86a3137992fb813291a8c8d474352235290d140d17068d01a380d120691034d01b601b140db606b38364c1a64139e4c4104784659a2e7c0b7c0b7b098d890782ae0ad382002986415a6842811dd0cb34338019c85ef411e117568cb342b302f6817ae26085305a33980b800a7b4483a24d81266214e08f085c1448f08ef823c232cd174ea6000483a47bc0cc88cf730b90478449b81268429c11e11966866442e0a19e8092229ee08008bab44290213c15a685ee04cb235290d1c0d3211dd040045d5a6d004b82a5c412ee0265909948bdb04af019511b548dae434501a380d1206ba354904784659a35191a8e86a446a521a281a2e0d1a034701b601b140d6706c9836b80ca88ca746370199119e6067a05d3a29ed09221706175685ee05ed1a6185d5a6d2c4b4204ca52d4896dd12f4257645df258146b5410011756a58c040b21a251a3c868a068f835a81b540d9a02a90329d34ac2efa175686b8435d21a280d1c0d9606d7068f85df411e119668d4643522352934d6868a068d01a38353886c606b3836b8196c06544db8819c40ce00a7b45d3a12705cb42ead12b6099646a5269ad0d1c05fa06d70ca785d5a17600bb407fe4d35864bd132c84ca46d5236bd0d140d1f0344834cd2b9c1001080408522abb1d8508010a6b45d5a32cd49c28d06034402a181516256045dd817780c600cbf03bc017600bb407fe428b2424823c22ead1966a52442ee02ee8183e066203ba03e4c0fe20ff305d783fd920228516039d236ec1bfc253003f1294dd0d708d73435d235d90d140d1a03470347c0d340d6706c9836b81a960baa42ea21951132c8b7f027c1aa2856b215a9153c04004c6c87584271c205a080098d90eb08649d132c84ca4699225580d1c18ba035d081dcd0c410011756a4fd0cf4894690a900a92076b01f5031c42b4a4a2c877103c488978f35c10011756a510475f81010176491560800847845d5a8aed100e047a077b26d00497424c6435c21ae91aec868a03470347c1b2c0dae06a59a49927ba14581fdc0fbb077b03c9cff2c10011756a4ef42a402a480fa80fbb4a1e8ad2927621dc40f12891e0800a4e51273a3afc080891563fcaa4d51ded0bab45d9050841dec7f96080084785246a1020081208b603ba01de124e469ed16f40a9b08360d9285d5a32cd36960baa42ea22df82a060bbe46cb21b310d140d1a06d5036cc2232329e17568ad642b5215491ad48d6b43450345c1b2c0d4705df22fd826542ead495a8d1a06c982ea94954065446d721a381a9406ba3ab10d46035c228385d5a1a901ae6756217568cb345ed019c015ac85c146b92345c6c5436491b268d17068d035ac1ae6910a17568a2b0477a34b91a64868a0347036581a9406ba04cb2132915ac856a42f7227f8200229ad1756a46642a402a480f8207d407d503eb81f5e0fb607db82b490d708d73435d21a281a34068e034d01b601b260dae0fe40470c175485d4488f03e7d21ee22a407dda2c680fa28fa644f308f7d0a2046524882878903c601e401456136946a321a911a94868a068d01a380d3406d806c9834c82386625e1e4e8d0a028b06d0026d28d4646a3a1a911a96868a068b834681a3e069a036c035ac1b260d760fe40154856b490f518be0fea07f9a2bb8535a2ead1966a2ca4318018c40c640c66065f819801d740ef307cd03fac0ff405d802ed032dc197623bb05158636413cc242303ff28f0d1e848f5c08008a6b51fd0205945fe0fd2520a228c81ef69c0444ad8231c1a5e938113ef240b03f222c7847be07ee520621a280d708c5e46c811e208f0a3c5054f03f494802868a034d03618120ea30146c30d2e035c01b2011dc8ad242ea216891b0c10010804235f11ef01fb914d689e611f828f143a6a3f4a08f087e4458f078ec47be0fd249d282ea90ba8919411f121a280d341a9245f30d2e0c9a864fc569416c8f21429ad14640f7b446d025dc380899c70a110a4646c106c846c9a1a281a34069a034c151e82002195134d60daa46d721a280d1c0689035d07fbc40b42e582ea469ed21b2870a080086544d35813291b5c8852034701ae82b5429ad1a1405380539829d80ffc89e60200211e114d6a35051b008e690804235f03f728e701ef68a320e9a83f4916f421c24d1384e94174c86c251ad212681a2e0d2f11dd08da0ce4235d820028e3d463088c7040b21a250d18868a068d034b81a6e6f0a080084784479229ad46ca08164344a34590d18868a068b834681a5c06ae036081b201b0e0d370477a23b943840907423003f4909302301024d013e90fdc8ba649a1216c824b210cb42de048f00e7098840246236f80a50089223c108c74631069a06c308c04483c74d43f74118918c48ca511b64c7611b4283e114c12860dc039ca1536059643612345c1ae40d92056922e990ab80ab6172d07e442c5078ec45be230007e928c8c466e07ee4ff4816c81ef69e42518c211884678868a06970701120266f0a08f0869a035803618460c241e08f0a3294345034b81ad406c40364023bd11dc8552056921688174c891e0b830400434483618102c88db02ae05a6823c28c300fdca317434501a680d600d8611830241d08c21c3c11df0d2e06b501b100d9008ef44772558408c20ad242e0816885d347fa41ef6895b0e25a13e925a81a26460207ee4ff483ded11ae283e08d86ebe45f485500232023bd0b3090d61a5f1c7302002100508f08fff034481a680d5406d1040b24e79108e0d2f4415a345c0d8422e60483a4e34187c8b920b7c08c6165f049810d183da90974044c138f06b846b921ae90d140d17034701a240d3406b006af034c8378e0400423c24e7811dc88ef47e9279090b641c970fdd0b1a11218894915dc32c9387419620a700a7308e1a49f00db08db34345034680d7006cc45070a2b455b055015ad0689434621a281a3406c806d982ea93f8417520db00d9305d528a902ea48978451a229f513ca1a281a8c06b8113f2283914805c1823c232cd171e05c822a30cdf0cc90400514c881686df0722861b83179264a663240f68d1a06d98470c175485d448ca08a182004111890ac11e10920049113650689468f21a281a3e0d46035c03669141c15a910a41d6109950bab4ead813290ad48bf6177d06cc468d034dc1b6611c331330400423c232cd0d3406d808e182ea90ba8a26b0483a170009220664467ba2648200211e1196688f3024e0517d19cc0a7b493e0359d3cce265a08f089371137040043642364d0d140d1a034481a901ae60ad6503d82659106e205a3cd686c846c9a1a281a340689034c035cc0ad48ad6451598ec8ff2a79ad0d9096053fb70a6b45d5a32cd183e0610030881848184c0662075903bac1f2607f105d782ecc0cb8065e108ca2b9813cc040050bf088650d908d9246c9a1a281a2e0d1a0344835e80d30081648a3811e1443621af45bf815d912367d920800884b3ffb21f342002100508f09f3205158451c440c84980499023b91a5c868a034482059108e044c0415a868c7b34100143f28b7f10c1a2ea90d14053803448349c0d540816444f21098270c100108f08907509221a6910964c7608f0a1df07fb234280a2c05d445d52801c16fe0907424e0451c435e868a06a301ac81b540996453da13e032a4100108f08a6b48a388658435e868a0349034b80d5006bc051588704120e8d37468d01a30102ca1bf07a92222c329c8a9b07e7223b911b61c0403f6286c47bbc2a6ce5fc86f5111689572701049a11dd0a6b4ca722a6c1f9c8a2b04772235c08d8104a07bba1fb11ea48a3202d91cb382002100508f08689034d01aa8102c890744238126010569a8e447923128114e062e4398a1cd11b760dc706ed0374c091898840447045885bf82e99175485c6029c029d84306868a0355027181ecc8c4a0453818b90e628dbb0717838e80ae4161208f08d2e035e015d9123623be08008401423c21008082c0a9e0f9b03fd942a0215808a3820ad08a20a2b10b2885990d14069a0483a222808c21e5f4477a49ac6bd48584200410011456215d4345034b80d7808ef420c0aeb869f01aa8416220c1429c05d48200236491b268d17068d035e80d301f6515d70400423c284fd0d908d9246c9a1a281a2e0d1a034d035e80d300aeb420c02228120e893211d704784fb18847c42488937049901751174c8a7605bd023b91a5c8d32434501a381a4e06aa06b7035fc1b0c0da7035d011390b200ad24ff3864a455dc11e111368907434a2345c69b411e111e6088a044da797d20cc349e08008401423c21f8915ee208742010105823c81e3b0415a1144414e868a03448349c0d340d3e035501ab01adc20f607a9283f841aaa0fb4479889b86c9a34680d307fc641aa891a107903fd90a2c6a32186e044a0cdb0669862f410050ca20a2b0230823bd1a5e8d32468b81a381abc06c206d301ae841b00fce463b883701ecc8c4a1052218b9085872963fce09c644f3814d84fb4154015a4a08b157704784483a82c40ba88ba64685014e014ec0ff65060a1139328a84e14697a34c91a2e068e06c501ae83c54170614d689c6049d23d9908d408d70236031281eee87ec4317219380a6009860398a36ecc8bc11e10b8c0937024e01720138c07ec47b322b1c1894480e1a5c7fc60bac85f60ab108f24535a196918940454031721cc50e648dbb06df037681c74073a0c54a1cf809188b0a461b8171817360ba6466f216f014a443320e02275a0b7c08cb05d322cfc597429ad13cc04004f1d881901fec8d0a028b0804940f68d1a06c9a076820021a901ae604ca4429056a8200217511754a0654429013291a8e8d4a46a5a345c0d1c0d1f06b5836b81aec065450040ad688ca056a8200281250d348d36469ba1a281a2e0d1a0697035a80d7006c806c701a30102c8a2b0477a23b911ac08db021402e5815a48ba642ca0552830d0171057b41001405c08164344a34590d140d17069701ae00d8806c806b7a03a837e037fcb1f41bf0cdf411e1145608ef447721188120e846c024d02aec174c8ad242ca05c1820021005108e082b4224028ac3ff88d2e469921a280d1c06aa035d015a910a4084e027103d99189408a7031721cc50e688dbb06e3837681ba6188408b108164344a1a281ad406b80364036a815ac8baa432a22c9c2a9410010d348d374345034681a8c06b8034601329354615aa145623ba08f088ef44772235811b408db0483a3ddd0fd888c60ff48fce85158231c477c10010a2c0ad6441b899686df01c682bd429ad0b647f9a14ae6e921464790a3f8a1fdb0ff021a693fba7eb23f909fd3436c22a780d147302175686c846c9a1a281a34068906b9861a0e5b410013f9086d846d9a1a281a340d4606b501ae00d181fc0102d04784659a470ca00c1b3128148d1a2671047848758cb38200211e117568cb3456b215a91574085202652264914ec05ee02ea22ea9177c86cc4a05034680aa48db321d7040045d5a1a691a6e868a068d035180d70068c03660205915ac856a455d02148f2f410013ee81e6b0fc687e543f0a869a4fc90d37820021b611b66868a068d01ae00d181a93102d1f7e0fc2a1b611b66868a068d01ae00d987e0e23861f8117551f7f42a88ad688e1845542ea474c05d5c2ead0d348d374345034680d7006cc056b2557c0aa22efa08008bab43642364d0d140d1a0344836581ae60ad642b52557c156c0bbe42a88816820c028ac477c100108f09f4844190106011141f4d45bd028ac11de8d2e4697a1a281a2e069a06af03698120e8c7705c98175114e613f208f08ba649a022e4c26921af23cbe86bc46bd21a281a2e0d2b034d035ec1a5e1f3d0ca50ba6823c22dfc120e8b9302ea2486914ec65160a2c1e64056b27a64f2fc10013e340ff64685014583e480816455b015a9396a86b8421301a281af62bea08f08689434621a281a3406c8069b82ea90ba88b7f243b0400423c219443da61f02040b21a251a2c868c43450345c1a340d2e035e01b200d7c0d3702bb22dfc120e8b9302ea2486914ec617e08008ab60f6f07bd93dd4869a469b21a281a2e0d2e035f028acf76410010aec8baa435e235e914ec068a068b835ec1a5e0afa442588ee823c22dfc120e8b93044d017510af8853806bf223581274868e0d4304784364236490d140d17034d035ec1af40afa42bb2226883dc100108f09e85455b07b090d908d934345034680d340d7b034c02be91134084b0483a246c475c11e13d641eb745738124015a48907435c22e4c0d140d7b0af9047845d3271d417261ea4120f0400434d234d90d140d17069701ae00d7c0ad2457d22b9c10960baa453b08ee823c21240123e091b05d5214e014ec1e98454d82b49268090681ae504004477a34b91a5e868a068b81ab00d600d7b06d3835781b4c0afa4647831dc084c084b02848279c4fb4100108f088164344a34590d18868a068b834681a5c06c8034b01af81a6e1e7245c982e38120e891b22fd047845d32175124348490053b0617c483c11e119668b6f02dc0ba6841b834681ae62b5a080088320419826592aae2b5a153c653a177c85ee132504784659a24180a380a3a051d814780e980768076981e041efe0f8e03e403e481f2e07cc047d832f83aac8ae605159e3d8477223bd11b608c7102d1ba30e2e818b9395e478a2546365a16be1e373c710dc6480b1c8284bd1bf285659e308685029ed1ace8d1a035201b583a8e265a14d687ce4344070303bc49df93c4b040042b522b5910a40550102d1e160265271ccf10c2328477c10011756868906cb02ef912f40bf6040b211900aa01b4411df040045d5a3ffc1a8c8d4a434501a380d1206aa06cb01b380da20da70699072783ac28bbe4477223bd161e0464040b225e810960428046d013801924062017ef040045d5a2eb8153e137946a3235291a96868a03470347c0d120d6e0699035d815a68ad64587823b9393c691e0800885204279b458535a2ead3afe8586058782798228e1dab45d7017a826f28fff06a32351d1a94868a068b81a381a4e06aa0368835481a640c3e0477277181eb684ae3b8504004270a2719109e226e27760c4a0453818b90e628e664733a1cd11b7606e003710371c1bb40701037301c401ba61c894c4201161110e1650026b0f4685d5a766d1a8c8d4746a52352d0d140d1703470347c0d120d9606b5834c81aec1870177d0bab44cb2132912e41d8a4344a34790d140d1f0697035a80d700d9a0477a2ef92ac20bf615a704004ec0a36590d140d2e0477223bd109e041a102d0a6b4eb68bab88f2075943aee868a034487584099489723ae50d2e06b501ae011de956115ad0a6b45d5a74550d140d9605df26d500978097607a323db91eb68c3734ab1d5b434501a2426f28d4a46a5a1a381a3e0d3206bb192685d5a35180d70099642f70ad68535a3e1913cc1d44468301a200f9c8516053da359d1a3406a4036b026590b600bab4d2a22f6c32a4162016be0a2b0e9da342814f69a5446b3a502ca1741f3938181d1303e2274bc1f1685b2085c8496421969a7d1cdf155f177d0bab4e5f074550d140d960e9182ef90a9c0ad646bb2347c1a964de608009868455b81ae91aec9cb543470347c12f40d3206a58205911de841a132d0d2e035c1926820022de815361cdd4e5f0740d0d1406b8036081b2015a48ba642ae02cfc102c8466165d0bab46bb8365839e00bbe456b235c91ae68d76468b834681a3e0d7a06c98352c393e099642b8017b02ba4100130d08ab706b9235cd1aec9cb5468b834681a3e097a06bd0364c1a9608164e4f826591064057015d50bab4e6021a280d120d7f06cb047b839940bbe4c34235c91aec8d17068f81b081a960b2e42cb227c84cb42ead15ac8d7246bb2345c1a3e06c206a58165917b6265a0d702b5a16f4165a17568689468f21a281a3e06b806cd05144285c2efa099495570ad51c5d0dd1818b9206e9321261f1a860e44a37391ba68dbb06e38394c0e74073423c50731439a236ec1b8e0dda06e99c9985bd1c758200223bd11dc846423cb046e141f04014e4a88f2846d811b0dd946210116688b2422882298224c20ae124c234e0cb48c7b0655033790c42301e080288f24c4204758116688b24d48848c86dd236fd1b7606e00398839dc8f1444293754134a1ca68dbb03989c708200a49c42eb42c38171c2e9a0d1408ca2fe90d2e3809062e4dd60c5e8200a17590e628e6646dd81b801b740e53071582b7d15bc8aa702aa02f4d0ac420ae0c5c905418bd1c310cb51c52062f21cc51ccc910706dd81b80323c073a07391c25884c030c80c3419c60c5d078c03c8049f09b4c2ead196688c70e02234b91a5e868a068b81b601abc09f6427e2319812b60f3a2387138213ed068a0d6105d643172317917fc4e620802910a4269212c8086020ae1ca68e5646dd81b800e620e6f073b818b918bc8cb2432c233a8844c17590cb48cb24e0c065882eb21c501cde0adf456f232c90cb08bea03008bd3863f031ec85d4325866f417590cb4864c064d90c389be06f891b760e5309071bb08535a28c81edc9c000e02234c90d1c0d4a37ed04004477a23b9118e601617568689468f21a281a3e0d4606cd04de4177c84bc0995040042652265912ee095b102d06a846a921a281a2e0689034d034bca8f418b9375c317a0d141aaa1cac9515437001bb8c42411b049d410051be407140268a2b7d15bc843023cf0dba46e3236ec1b8e072c2227040146e701c5011648adf456f22aac085c20ae238692bf036c21b690d140d1f0697151f8535a28c81ef68a0f49bc09f6823c229ad14640f7b44772118811ae241e3746062e4987a39bd1b760e53039d105c8729838acdd8461a840b411b0477447a4200c17205a5c30d81866671a0c340c32338d040142eb212c812cc46f21b760dda3109097309c3109809212441cc8f417590e748e7746dd81b800e620e5608468c5e8200211e110f6087e09b10cb346b3036ac369029ee37063cba175686d846d9a1a281a340d46036606d690994899643a4225d890fc3a5824469b5a468d0d6784ad09968200211e11b548daf43450347c0d12069a06998241d11de88ee423091e585d5a32cd1a8c8d4a434501a381b2c06d806d7019910ca88ca746370322c5df4265912b4040045d5a2659099484ac04bb012e8daac1a300d4806cc04cb22568daa469745df42ead34bc2efa1bd60e0e04b70a0685df219910d988d1a1b670bab4364269386c9c19e8653c4a9036c44894483c23b91a64868e035d0ad384e3097b8d6606cf11d6e077835910400423c22ead19669b154204822d808b808ba0d4fa36a91b568dae43450345c0d1c0d96036c01b701abc06c206a501ae8132c84ca431d01661165e85ee05bd82ef90cc88bf602fd02fc813ec856a429b02e7c33e4100108f08bab4659a6b21101e08fa0d4fa36a91b5686d646d7236bd0d140d17068d01a381a3e06ac0358835fc1b2c06d8036e035780d840d6706c9835280d740d3304cb213290c741ae245bd8199135c88bf602fd012f017e409e70d7422e7c2b5419f10a6c09f642ca0ad385d5a12b85df42ead174e9ada05df217b80b2c859142d008ee8659a12f012ec1ad1467b82e3c14f691ee04f78b2f8659a199114be4a820d140daa353f136946a521a381b5c6a7e35806a8208f085be05bd864ac120e91b1452f19f88200211e117568cb342a402a4c1f6c1a9f46d5236ad0dac8dae43450345c1a34068e034d01b600d840d6706a5026590c74059842cb2247813de0b7b353d0ad3442908168483a127053dc69100c741952120e937f0cc90cb346a3235290d14068e036c036b80cc88c87194f0ab60ad5049c120f0448044f882b854d90e387b32296c4e3412b008886a26188e1a0a132c89af49120d4786ed244200ddc8ddf43700371c1cac0e7a34ef0e7a23c50dbb039d114f85bd016205d542a391b761c3a2074478a21aa395a1b748dc646dd8371c0e62072c081d0c5e8224036f80dbc20ae17568d4646a521a280d1c0d9606d7064bc5df431c812b406544cd38996852506648d2d040086cd220591a3e347a132c84ca4256025e840b42fcc569c14c0bf9c2ead0f900f970911a1ac91ace868a068d036580d4806d605df268f8265410a055dc31c80ca88daa46d7a1a281a3e0689034d19f982fd0ca785d5a68c10d140d2e06d5064bc177c86cc46cd234681a3e0d37068f139e85d5a1a240d340d9609cf22ef91a66992f468f8daf8363236390d140d170697034581a6c4e7a3250175a28be2e9e080288f2422c222c91126085626fb0400440b212b008340f5207ab065ac3d64100108f08bab420401024116c08fe047f812000ee8077803b223b191dec88ef4697234cd3398868a068f825681b2c0daf0c738bbe8699939e8659a1b600db8067c0cc908f245cf015e115e6849617150d1a0d19052e0cc90c7e0a030c4a13a70622064d8c078515828b83d0411e1093408ee4699a347c1b5e1952310822ca189413aa08942bda0bac865a4633831ac280c1969173c0ceb171509be44d52229c22c410050bac8a9707dd0668126b6932e1c67046011df0d324347035284cb425a84dfc23b923cc1ac20bac865a4623818889af426f93280317a1b2c98d70d990dff30f5197319bd040142eb21528152e07d0461b997584792196908940b1e062f21cc50e648dbb06df037680e34188445b982ddc2bd410d840b443686a5411610e688dc71ba705860311062e845389aa8200a17590a940a9715e704014c36a20f815fe2bce0b822eaa26c426aa11e4891633110dcf11670b1e02250116118b489be427309aa844b1353858f011282bd411284df453348f9c100511e4844002210245c1d7609be4808a43486ff4655c28041ce91cee8dbb0370037c81b7e654613548dbf43700dfb858f011289adc1708913437c91be68dbb06df01bf01bfe09aa13770bab4477a34b91a648d33434501a381a3e0d96035d036bc177c856a45f98ca78729a1cb11b760dc706f903718ca8c38391c1e8dbb06df036e81be614cd09a50c37058d8c5e85d5a32cd0c20061215d7047845c702e4c30d445fa0b64496608f088ef4477211841264241e23ec1cca080098d90c7408ee85d521751287e1469434513f885d5264ac2ea434b81ad406c80477a15490b282eaa17568cb34318018c4653416f816f6517e0c902d2e323c2f4e3248056a4c760ad6835c235cd0d140d1a034d0364cc4bc394d1cac8dbb037001cc41cee101118b70a6b438201c20143c8a1f451784f48200211e117568bbe46cb2365d0d988d9a43450345c1a340d1f0697035a80d700d6f069b8347811de88ee49cf062650b100b0f0ab082b4d08500816455da118408d8241e175687d803ee0bbe85d5a317c1fe62efa080088ef4477220d80850205a0ca8863a2b1505880c6c861a10d708d73435d21a281a34068e034d0364c1a64625e0d12868c4345034681a6e62660bac8c5b462d240450c124d7614d685460c42237690ddc8dbb037001cc41cac18c2458f030dc1894316e0bac8fc603e803f2817a68b1a0625030cc62dc1128186e26fe08940c372c5d188c4535a224c089018a946dd83738314a88b242a00404530da9360266508f24535a376826a4625a080285d646e701cc41164862e462da61b517be085705e9a5058a0e434b80d90151a1755040146dd01bf00e02082b426a12ae823c2276c30b81852120f0c4a0453811611b9c8dbb037e01c0409a813aa11e48a6b44a50252c246437691bbc8dbb0371037f80dfc09aa137d139e3063069a469ba1a281a340d2e06b501ae00d1808ef44650231cc18c10051056918008790461120f08a60919040042c414328535a37391ba48dbb037101ce80e2058d6126423ba13b409db0f430478426521a911a948d1a03470359c1a640a7b424708ef823c2276c09948d474352235291a2e0d1a0347036281ace0d930699029ed11dc939e0525012680ba88ba742c405c1820f09ba8200a17591c740e5305e9a2a58152e0b1a160d040146e585ae4b1a41001102c8aba02b522b4d0b10154a2aaa10060bac8c1e45e9a4cbc397423c914d6865a47ff85eb40f548a5202940337909189646024c011481326895b0bfd22ae83008846a046d0236c1ef48fdb4868237991bce86f446dd836f80dc0070e070501c28930c236840b423b91a5c8d32434501a380d220d27035d0214d2abe227a08008816481021a2508c4068a069708ef858d0229c18940c5b49de09d685d5a25c812ec05fa04bd02fd809780a6b432d23ffc0948176707fd01d681ddc07ca07f303fed0fd08f7a43da214c02f988d0b0687032ac19bc873a473b236ec1b7c0dcb038485e5c50f429ad0bac97b1439d239d91cee8dbb06df01b801b96070e039081cb80e120e0b039005e5c151c860e450d228790be205f0027a227e80cac064e250d0fff0bc9a5eb00f5496462d2f08f24535a19690a4c052805290123119bc8452032605e551b760dcb0bcb828790e1486e0037a038180942868013ad04004b400401838201c20bb44100511e48a6b42eb219691ffe0a8e4387238791c3e8dbb06df01b800df8070103840394c1bfe06e605e9a17c817be1769426a226fd107408920225010f109188fc7442b012600b100a1e42b5219300d70953e466f21a2819be4a3a114e13a209e8286e14d685d64baa859e82eb28c0f05e9a5d6d2eae8530076703a4cb91c3b2c0e905c8e1dec075e2e470e56498396658200a23c914d685d6432d2319c0c680c6a063583f4d1ffc87be47b5a1a200a600a1b438421c250e148dbb06df01b801b960dce06ff01c380e420dfa070302a392e5a04d409ec813a108788452041d820f809189313167708f24535a14a009188452027422759136604da0315163d8479229ad0bac865a4b3d027ac2d2a16f0429f05c2114cc05300533812311efc8f7347b701ee819bc8c0f0b23031e8170e0bd34b4b8394d2de61e8a11e48a6b42eb219690f6c8f5b03d821ec41eb48c0f0b23014c40a640bd34b4b8123119bc8e5343d0a31e8170e0c3606dd839ec33c429ad0bac865a4b6b01ed91eb607b107ad2303c2c8c0bd34b4b8394d0e548e5743d0a36ec1b7c06e2038701c240e0c0a8e427a02948253e286e08028a6b42eb2599417a685f202f802f7c181e0fee03e701fa91efc96460b4b81eb12d700a8e4387238791c3e8dbb06df01b80269a8dff037302158137e883a087904014479229ad0cb48b9e0806a14a014a4070143812381909188cde46dd836f80dc0062406e581c840e480e4e0398838280e140c5b427a02869163c0856023882e2c08788b6b27b109db04ab899682002100514d685d6439d239d91cee8dbb06df01b801b96070907058395809e80bd3460781ed91efc8530050d211a810ac08ee421e234b9082c4a8a14d6868802a002a1820228c53062b01ed90e748e76439e236ec1b7c06e2038101bf813ac933204e9222ac2c68135211e48a6b432d2394d0e548e5646dd836f80dc0070e0381037ec151c900d026a013a113a4845203120123114a6337a080288f24535a20e81124043c42462215c14cc100d151d0d4646a521a280d1c0689034d034c8a8f458f41354137a11e48a6b422c211480918852805472272c4dd44044547410051b960dfe021e210784dfc36ec6e7426fd08b08dff46df0dcf8573016202840047845d5a32cd2c1e8906047d832f82c340ca7432a217e817e6159d0ad50daa436b236b90d140d1a034701b181b2606ba02ea2557c5cb411e1196696040ab122dbc0b70077105d321b2128ce868a1b2d0478424114f48200211e1175695dc420301204101408fa0aaa212901b548dab46d7236bd0d140d1703470347c1a5606ac0358035781ad60d4a035d034cc2b0c08ef447722b4d156e0bf605f982379099489934537813d8507411e117568cb34ae0a2dbc0b700cc703b8812902b2e0ba74653a19510d908d9246c9a17e817e6159d03450345c1a340ad34356035781ad606a42b0d04a4023c22ead1966958a43b4023dc11f60cba065f0565c194e865442fd02fcc1916159d0aaf82b4d2b4208ef4697234bd0d30868a068b834680d8c0d8a06c982e580b822e9e2ac289f206b5a49d44c9c1ae91aec868e068f834c81a9654721b568dae46d7a345c0d1c0d1f06b581ae81a6608ef4ab08231c28782b4e2af48daf468f834ccabf415492ac2095b04c9a265909780a7204f389f38200211e111de88b62ad30bab4659a329d0ca885fa05f98321c0c700664436c21a281a8c0d6a035c0264d15a6895b0aa50daa46d7a1a281a3e0689034d034cca8f41620a81c1001106c154a161e055a0ad5055215a70400420d020d813268ad346a5a347c6bb4215c4c54100108f08bab420302018101408fa0252028b8194e8bf30645819182a7c0ad342a9235a91ad6868a068b834ac1a5e54e20d7086ba434501a381a560d32046f08ee8653a1951190e1527031c06648535a19690e740e7f080883379188e0b9702990682832d24044991c1b611b6686da4345034681a3e0d2e0346034e811de937811dd08ef44f9099388ad05d48653a1951190e0c6f0cc904014729a1cb11b760dc706e7037c81b8c08b344592134523ae134a202241720bac865a46138185062d428a8a1ec100108f08bab4517050f40ad48ad645f982a78194e943c46d7a22d81a3e0d3311df0400423c229ad17568fff04070203c10f4087b021f021f810fe0e87074b81d381d56075803ad21d70101408fa0a2da2798167c14ce02ea21b211b26868a068d036581ae606d60a1702ef90ad48bf305170ca782e314ba8200a21cc936436e91b7e8dc646dd81b801b8e0731073b81cb081bc37c90df48dbb03700394c0e740e660808914f85d5a32cd292014a70a17015a9177c8d9646cba1b310d140d17068d01b201ade0db305d522aed16fc439217568cb3435c235c91ae686ba43450345c1a34068e06cb01b601af40d9306d702ef91754854e05bf02bad0cc88bd60679865285f705235145c50f6175685d64659a19690ad48ab305fb02fcc0bf0055a058d028b8194e8daa434501aa80d8c0b964679033dc09c8074846250229c1614932d071d238ed17a68dbb06df01cc41cec1011066f2186062dc2dfc16fc517e08008bab43642364d0d140d1a0344835cca1a411e11966869a036c10e9820021018101c080f0753a512428a0142e0a16a2a6c56b42adc2b5432cd1b2c86cc4345034680d900db328850cb3435c235cd0d140d1a036c0364c175485d445bf106f85d5244c02ea44f9c659c100117568aba05f982059194e868943450daa8a1702ef90ad48ad6455d02a7840b4153856b42ead177c8ab70645815a90d708d73434503468251c8d9305bf0baa82a713ea855b8322c0ad490db194f072a472b236f80dc0070206fd939782eb239d91cee873c46df01b800dc40702072b01bf820d4274e1a3435ce08f08cb346cb21b310d140d1a0364034dc1b660baa42ea22dfc16fc43a60bac84b805e9a25fc4cfc1b88383410011a5c06b80364023b915a4925b05d5217510850115a455da34d91a2e35be19668d0a056b21ae11ae686ba4345034680d1c06d806c9836b8175485d44653a2df888cc4cbc5e9c4d5c200c10051076083e0b3d0907424c048c8257099385d5a1b61279c36ce172e1a0a0d140d1a06a301b3026f22efa0d04850c131708f24535a1969186c0cde453382a390a5009b60246222a827544d28398c17590e748e7746dd81b800e620e560821862e89839011829c029cc0a7811c3495f81b610db4868a068f834b81a744e7a16f40baa43642364d0d140d1a034481a680d300400423c223bd11dc88c60232137485f30bd38200a29ad0cb48857021504cc913a68a6709a704d4842904ca844d02358966c213c26542e680c484822148c0462053da23a913e6850413cf0d2f468b8d5e829109ae852f0a7b89a40d468250848c8535a28d8236446d6095c265a08008478446381188102c88d6120f0ddb46ef236f80dc40702037f108c89a88cde83811332842b8c07820022ead129e040045d5a2538131e1df21894058a18b5070246df0e76866f22f4d24de39de264c2bce18944cca0dc41c420b142bda10ae042a09d1061a261106e21c6f0b86125f0a660919048c473d2371c6efc30d866f41c100e1004f414350dbb0e0309074345069a832d232c90cb08c7b212109571e9f13181ead09570f490bab4659a18400c2405740fc5065a433f01a005a9436cc8e1c29ad146c04d24857248ac6fb410050854085713ad0dbb1ca710d22023072a472b236f80dc00e3b0719015c8583c31790e348dbe0e650cde46238c5b88690e6f834501b608e1c312892441a281a5c23ba12748a5e0cc909571e7509571e7d08f24535a24ec127c2a3a11e48a6b4493824b85474196919648658485c231e80cfc0e56466f21b8073bc175925d012f14737a39c91ce68dbb037001b881ca60e6606fb013492214860005e9a17d01634317a11e48b3a49220b378659242e118fe063e0729a36ec1bd60df2025c04d28200a4b6821708e5346dd837381be4073102692442910b60b1a0457a26dc62f439bd1ce68dbb0371036e81ca64b3a0d141aba0d34241e11e4865a45b982dd859bc37d88f9c11e10d340d3e09350907861da17d0269417591be40e6f095a21349221486584301101a8344a1a310d140d1a0359036cc93b413041936286e0be812e2186e26ee12de26ee1cbe07310737818b11964863e1877040142752216c4e9435191a8e868a068b81ab01abc09e709f50a7b434506b2840b21a28344c291c53dc193066f41ce91cee8dbb0370039bc1cac49320bac8cb2432c243010c7c073a45e9a36ec0c040df222150bab46bf836580b200bbe455b90738312018842634164859d425cc14ae49fe0bac89ba44df217d04b7c148812ae098f46a321a910d140d1a036c0359c238629ee1a2e351e1ffe0ec743060eef8260013048e2c1b8072b41e010c9c1e2210de20ae1a2e34be172624ea0d4c06aa248b04004433021a840b429ad186c0a52137d0a6b464f014c80a1c8a8e429304f482ea22e4c927419691ca68e564852236ec0dc00e6f073b8196119648c9721030baa489d05d482eb21961248e32ca217018ba162e18ba0c7c0c9b17a709a609c1092b11a50c960d0507314733236ec0dc0073a073910c086ed2377d1b760dc70737839e886a4175915be8ade455511f1862f218b91864419e11e4865a42dd02dd85a941b88739c11e1196685240525112a8320067882920a7b868b8d52823c232cd14740a3b14f7095a177d0b1723e90b93120f0b870cf10d1a0d310bab4659a18440c242bee2424175a19668ce6033909b2856fa2b7915540abe17a70714438b236ec0dc4073a073990c0864b86828200a10e8087020ae1ace29ee0c5c8b0a48fa8731823c232cd093405ca04772199121be34ba17d62f4e08f091eb19670dbe1bff0dbb1c75055e15bd110a48e004d282b00bd388f18e6685258ce7820022ead1526164616f605be22550adf488c02aac415c1a286974236c40b42798535c1b8037d4317920ca18ba0de224be0bac910a4269247452392060002b7217d85e9c20fc8e5429ad12960893116705b105530adf8200a442909a491c902b722c290844085b1057040142eb22af8157e0bd344b3882b8659a341c0d081992080285d64258812c017a684c210570401488521349098004b210570401443b021c8415c2d9c89cc2ead19668bb302ed0664820022ead1ffe0a8f02a403a6c1d3c0ed603b603c280f820faa07d703ebc1f668fb607db81290229c117b48c482ea90ba8918e056921ae10d74868a034701a681a64456a14560a2e03cc218307ddc4618200c364d1a340d7315a5103a43962371c0874043806e3082b86dd236ec6e5c23ad11de851211bd04014535a279815a486b846b9a1ae90d140d1a034701a681b260d3205d52175122b48a2b051701e611f768873043781a2010568dba46dfa37191b7606e006e381cc41cee072c229f04784477a23b9123c049a120f04784659a2e4c1724090742e00664858d105c8659a341c0d080664436c21a280d702b4a1b748dbf46e3236ec0dc00dc70398839dc0e584172181e060417a7072c17a7100010570b92225d0dc6480b036e91b7e8dbb0370039bc1cee43021b76376a0b900b8f023c232cd16fe0b7e0483a19911a748d1f0db5088e09190a6b42eb213c8221484d243172259c885c32cd0a2c10de4653a19c019e619920bac8ade456fa1588860c1a286c3417591be40731062f218b9221484d242fa018005e9c29ad09e413461b761cc60e628e6646dd81b801ca6073a073910ae86dd236fd1b8c8dbb03700371c1cde0e77039610ae823c232cd0d708d734345034680d3406d806c98439c175485d442df02dec120e85ca0cc9047844a30251c483c2e4833242de81754857448340d92834506d8828b015a10ca886ba43470dae83612345c6c9435c91a2e1b0a0dc01bba0bac90c70cb50dbb0e750aab15bf0a6b429a02e68250c1730250c31e833c4175919648658431f108e865921961192e0c9a066f218f05e9c2aa85e9c17590cb48cb2432c231e80c7c107c19bd10ad0cb505d64659219610c7c421214f68a5b120f048c4415a1bb90dc036fe2116196a0e628e6646dd81b800e740e7206592196118f442420cb48e53472b236ec0dc007310737839dc0c588cb2432c231e8844c19690e628e6646dd81b801ca6073a07391083864b8cde864d0c07864d0bd386190bd3826a09d3832c242200cfc337a0bac8cb2432c218f017fc2f4e1964908006750cde82eb232c90cb08be6064b0bd385bf890786ed21bb91b7606e003988395820b4317a19668d86036c01691171e1992151c8a4f19bd0d1703610b2e826a230cc5e9c345c6bd418885e9c1a2835e417590cb48c32030d103186e988b2866f8cde862f241403174227c246431790c5c862202eb2196917a6861806238cde86238186866f4295c12e6271e0bac865a46230189017a6861819bd052204ab89b28447882b82eb231790c5c8c3306230bd3847921ba00ddc08b24459a11481124123213b4408a0bac860806050bd382eb2196918bc862e4619830d817a6862119bd08f24535a1ba00ddc0e1f0733022c911668c5e444901370091884a0151d0a5704b984e08200211e11ffe07ca07d983f9880ac10050bac84b00258900386e3872c840b2241d0d188d1a1a6f0a6b432d21a181a1e337a11e48a6b432d214a014a4053e02462337908a4062413ad0bd34415a1cb11b8e371a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20370 24465 == pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20370 24465 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 73, 97, 104, 145, 152, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b52 b72 b76 b103
