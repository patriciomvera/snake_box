import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545476112387) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 113809185431687)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 26939175854093) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 17044108140551) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 1253401))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127548389367904913555996806)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57728185999399))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128104984289447)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 130303739125925) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 103915996881045))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59928551710733)) (.fork (leaf 51132458639373) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871693) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)))) (.fork (.fork (leaf 131406606508239) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 53331750395921)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470319253) (leaf 134704738771093)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 135804250415303)) (.fork (leaf 135804250415255) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4506093) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bb0f6d8776c2a4e09a712c8830fc469217d50b35825ac2ad6160b0e8585c2c2cb6091b062d87a742d3a20690627859e47701206986528754c3f0a32b106018314c57530ab319d4c59cc106523a98ace878d4126a08d511c8496a62be216f10f7887ec46d4121a98f9d859c42de12ea98600857c42d8e09c70ee38236c3db61ddb0f9d856ec2bb616f10f78874c42e623f29842487ec42a813729865287ffc52e217d514848d4a47452152911a44d4a6154a0ce517b087aec2b760c61046d87b6c189e09c716644e8a618020aa50ace83184189e16791c648b32411b61f5b0f5d8569c2a8224490600857c4154a0b530b7887bc417820931059887d6410921d7b05bd85f2415b61edb0b8385a1c2a4e1ee50551892043f660bc49664c56742af61e2717c44e326180216c70ee38236c3bb61f3b0abd8576c3de21f5919a4c2f042a8123499f2485b1c138e08db0f6d856ec5ec22c8910a4c3184189d3e498552856747e120c610627859e45c422c89046d87aec47122449865d82aec3db609db0a9385dec5f130aa306518c2243eb216bd0a7e87f7247130c010af885bc43de21fb1065085b44109230891c6082dec2ef60c3f0f6d8276c2a4e1ea716b08328a59130c010f9d855ec2de20ca11844c2a942cf217589f84c2a942b3a0ce517b087aec18c208db0627855ec3c4e1f590bac89ec415452909865287ffc2a523e098ea985ffc3ffe150d04af829b443621e9d0f0d8242c3bd61e9b0f468a02619661d429804c30043c4e1527046d87b6c3eb61ebb065d82e1c6de123f186008569c174e1fa7046d87b6c3bb61f3b0ec385b6c177636f1849a855045ec23f709578c236c3c4d32f186008329c3d4e09a7046d8276c3bb61f5b0bc385aec47013f718be087bc25ee30c01065d82e1c76e316f10550878d266e31e270a938236c3db616c70ad385a9c5ac1297184f88754c3ffe166b04b58582c3a16174b0b2d8246c60e21e9d0b4e8d1c63cda166d1c38c5c243fda08329838c27c4194a1fff0f14824a42e1127b18b5e82c643fb92bb185f6820ca67630c010af88789c2a4e08db0f6d87d6c3d760cbb1418486c63ffe0a6d0f4e85ad444821e1a9d58c582c2cb52ab18b85855aa65630ca50fc28300c17aa0a531258c55ac7163170b062d4a2c6154630b18f7a827d42f993f318ef58242c3c3537318f3589cc612161dea9d98c742c12352b318600857c4166215311b704b4c63db615ba9a98c56747f220b529c98c30042be215a705d387e9c11b61edb0eed87cec2db60bbb1418488c62b3a155304a985c4c11263fd10fee4a0c62de21ef11070855027fa3159d05a987af43ec61f330ad38236c3e761d870b78877342c6925d18fff828b44a2235511c68878b43abd2ed1846d8569a6da30c010b638271c3b8e08db0f6d8776c3e7615bb0aed8d78271a30b530fff8cb8466a2152d1f30830fa6ea316710faa85bc46b021e3499a8c269c6fc21ddb0b388e6026aa30aa50fff833945ec21ebb0add82eec11b61edb0eed8789c194e09c70fd388c4278a316c704e38236c3db60ca705d38f98260a308e30439481465922159c9fc8c554c12a6171304498ee463e661f630fee4ce4614f21dce91c8c5a543fb93d919b488e2444b2135918e8587e2a4b23159d05a98554c12a608e305718ba466a421f329b48c56742b4e0ba7046d87b6c194e09c71648c554c12a60ae316d04e24616a616c7046d8329c7cc13f118ace82d4c2e462d610fe182f0c4c2133119ab082d4a4623152d061f8ad845ac217229288c2a943ffe0c0b0b728f804187e092d19708757a4c230aa70f9987f7415b609e305e3876f2582308db0f5d8bd824823159d0aa98254c15c637209008c29343c9a1db30b764df8618020ca704d38236c3bb61f5b0f5d85aec6bc338e10aa049786180215f10b7887bc418e21d310b988db86109215410add8ab863db616da9970c569c4b4208db06388d3863e7616f09270c5c943dc938e18af885bc43de220e184988fd8618e2084897b0c57c4154a1d290b948212256c3159d0aa98254c197a2da096b0c928416a535618f138549c11b61edb0ad385a9c7cc3155304a98238c4741266185a985b1c138e08db0f6d8789c194e0ba70b918554c12a608e314504818616a61e270a938236c3db616c70ad385a9c4e4123a18b8987cca7b4308930f7e4b68611261fdc9ad0c5d0c3fb925a18af88569c3f4e08db0eed87cec177625209b50c74c4109126a18af88789c2a4e08db0f6d87aec197625209a50c25b4153924a184a98c28451430b730f994c2862b3a155304a987d8c6e431f7d0fee49c862aa633211590c56cc3e6533218ace8554c12a60cbd1a90c2c4c3fb925218424874c43de1292186618773a6243156d0b844848618c608729f10c57b410652e21855287ffc2b4e1da705d387e9c11b60adb0f6d8776c3e761e27063d8271c177623c1055187bcc18160b65061f824346d8123c185528990419461ef3060582d94187e2ec11b604870612161deb04c64bb06121a1ffe9b60c57c42ce216f10478828b42da238c1042485a4449830a1d05144e30613e21d530fff831242a621d3106378757c3ac61d8d0af5877ac2c16090b0ba58596c3c3617090b4e87a743fda166d04194d9062c16161a9320c567417861fdd0fa18773a4483090b04754f1062c160b8a9620c294411d6090b0bc54e10617861fdc9420c236c3e7530418ace82d4c2e8608c317804de063ffe0a0d067a4ee061546298106514ce0610e2084891c0c55043de217c1049a4d606157609db0bc34e6062d7616f094c0c2f0c2b3a0b530fee82d0c6d031fc30f9949a063f8608c30f994aa06194a17c50af4854e27903159d0b818780c3fb924818ace82d4c15460ca30fa18330c5e031fdd1b80c770c3e65270186008567412d215691c0048c063bb61dc69e80c200413e21d1f0b4f8e406130217090a85884063a1608ca9f00c2a9416a617f3040587cca74030c010ace87d642eb209690ab487864123238018fee8a0062a821dc71000c776c2bb5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff066b85a0c176d27358af885bc43de20a710438874c47c7208489a9ac30042b3a1f3b055d8236c13b61f5b0bbd8c2243eb23a358a8c874647b0932358f6d8271a446b0a930e7b4f0d64aaa16a6961ac57c416a609450ea289d92506b0a9319a88254a406b159d05a982e8c552a155293eac55ec2bb6230495eac581c180933d58fff85fb43b913dd58b15824ac4e2935d5855285b9465c23e0094eac79c44da931d5976a82a9243ab1d8716088a0925dab0cc30ae287f624dab0aa50f4987494150a1ee50562875e259ab086105b88d01418a138d58fff85a742fda3954906ac2d4c2d8e09c713308236c3db60ca705d38254c2aa6171315904d5563ffa256492aac7b6c2a4d39558fff87a7449f2169c90aac200413e20b110a88826041416150b0b058742c171608cb052885b842e1138558ace8254c4d2a1552902ac242c2d961d4897cac30043de216f104988ae5614e2154099cac9044194523958b76831327b2b0a7b057d85ba43bb125958552856743fba16e90eec85f6412ca1e231d8a49a5615c60c930fee4aa5618020ca704d38236c3bb61f5b0f5d85aec5ec22bc4984ac30042be21f51046882bc26e2b15b10ee449c5611b20a389d8ac2d4c2e460cc30f998f456162616f2968ac789c2a4e08db0f6d8569c2d4e2590908ac7aec177608db0eed8329c3f4e3530950ac5674126a1e350faa85d5460121fdd055e82a8a502b1fa712c84c0563d763e391ff2c236c43512fe59f62881445ec2283906534af9615460ca30ba18e1027bcb15f105a985eb43f5a0bcc9cf2c2a9410f20a790f3c8339415ca09e70af882d4c6eca17ad043687a243a1a37510eaa8da943b0e08db0b1d8591c2b221df49bb2c573c6ac9276584378ed963dc61f310aa987fe4154e0adb0b034d5967e4a33a492b2c77f42eb939658af1821ca52cb08010b0d8546c2c16170b05058212c10a20c5105708268413013c6584f8832943aa60a450b228799250cb0801050587b2c16d60ceb04c0877242a6a1d21047a4ce96180215f10e868da946ea21d870bc38236c13b61f5b0f5d82aec506136a58e868bd124d4b0b0d0ace824d43c6a0c9516a24f2963ffe1e0d045f4d2963e6609e30bb6821ca514b17ed0b844c29611da08729052c27a42a713f258600857c43ea20ad10444856743ffe1ef1045d82aec2d760adb04ed8776c168e0ac70bc38269c44621677049685cdc704a28190b4a87f742eaa1d0d0f1a4e096161a23849412c30043b0e1787046d8276c3eb61ebb055d8af164b52223899e2c20042e9608cb0b058742c1716150b06288c71613420ba104c04fb166af235991d62830024d8b17130b794eb166f3222389562cbd84658b25a912f048b162b4e152712404b316168e0ac7140c493162ad21fdc9c62c26f43fb928c584f88754c588a1ffe9fa2c2b6c2df52f458eaa878d26e8b308913a2cb2143eb13b458400826043a2209e10fc84f5163b0a1d1296a2c5d543fb935458b7087e4416ea1eb494a2c5b8414a1314597c28549a428b16930ee185bca5c8b080104ce85f9411193a458596824d418020b2d12224f116152a15409622c59b43cda25589222c8ea43d2a15409422c5a442a8130458552829e42cf2158e97c2c7b6c16f5378585518c10419453b85855287ca43bc21e5091c2c225412693d858fee85da42a81358586528754c3ffe09f30af9820ca430b15f10abd85dec11b609db0f5d82aec5ec20849063885bc2590b0c010ace855a412d228858fee82c642a8120858fff82e2c1096160b0b858596c2a363ff90f4e48c16180230890fac854644a0b1d690aa04e41610020a51062885d042c4209809702c2e2c3c9623f89302c26742ffe096b0b4d830d42faa163d05014d0166b22154a9202c27c42ee20b710b2485b242e113ff984f88754c3ffe17ed05f68afe62e121d6d041948fe62ee236f905b84b7e63eb616db0aed8236c3db61ddb0f1382e9c3b8e3b809b7cc27c418a20a510564829242e1122f985818580c3fb92cf990008550269f317b90627493e617da33589c7cc59ac12d6160b0e8585d2c3f16091b13bcc7a7476f323790b4e4ade62bb623011abc48de613e20c511f3c829426af31f5b0b6d8236c3db60ca705d3896427cf309c904a485c226cf33fe91e3c8e9e6138e2ea90f6d856ec5ec13c7985528fa645cb2215911ec8f8e467221fff0a868cee42d3a091b0e85825ac687133b9961c8582c2e96165b10dc830fc6b3225e094dcc236c63730ca704a9486e6180209f10af8856743aa61fff108c8313c676225e1063887cec11760abb04248236c15b609db062487d6c144e177b0b84855043eb21fed04b485da410661fdd045982f0c2d8617229f1cc30043d7615bb046d87b6c3e7616db111cc7bc4787317310aa04b0e62cd634398bea8318460720c4e941cc236c3d7530398600897843e760abb046d8276c3eb6177b148c8550247b30c010552856742de21f3b045d832ec15763599046d82b6c3db609db061f87d6c144e15270bbd855042a1a21190627859e43eb209690bb487f7417861723149085b0a56b3167906274cd6613e21d530fff855b412da25598b84820cc1596088b0ead48566194a15290fff4b966194a1fff1bcc830fc2a520aa50ace88464189e167916448236c3d7625a9055d8276c2ef633189bcccd6642de225a90fd887aec4b4208db0653896426b331f3b0b5d8236c3bb615a704d3896427d330c010552858a419ca2f610f5d856ec177608db0f6d8776c2af60ca70b6d87e9c4b220c3f128c855042b3a211906278cc6661121f59058c87f742ad21dce928cc8464189e29198fac825a43b9d21198fff831842faa166b04b5855ac2c161d0b0b858596c12360c5b0f4e881a42d39281985a987ffc123a20109ff4c2a9453d20ce517b087aec2b760bbb046d87b6c3bb61e2704e387e9c770129e9865287ffc2a522ea91fb48aba411b61f3b12f04aba618020aa50fad8569c2a8217310f78832ec3db6152719c88ee027ed30aa50fff886a411b61ebb0ad3896a41976) (ReplayFast.packedGroup 6 0x159d0abd8329c76061f5918448254c15fa27009f31cf77470052e638425887d42e1615f305d58799264c70ca505058542c2c161d0b04d58256c76e92863856185c8c3c4e1527046d87b6c3eb63ba38b6382dec6e8933a384938549c15b61edb0b3d82dec2d4e1f590aa98868e15c61ee89f51c3294109e0b8518ee85bbc5406343d1bc18808c714615cf1c418ba0a71470c01065282a942b3a1fff0f8f878342b9e3f0316418e20c11b60adb0fad87f6c2bf616c7054382a9c2a821fdd0f728254c6a061cfd057e87dc42e5e1ea10be2857a43c220c6106288f1047ba920239bee8e50c2b3a1fff13a189044154e0adb0b3d82f1c121a0c611b6182ba417861fdd0571826542e861dbc9b61c267469ea0ac3047082f6414a217a90b7482e2c3f16083d0b058742c1636082b0bae87fa4173127438b638236c14f60ca70aa982b8c2dd215cf12a1c2b0c17b1394385528c10c2d8e1ec7046d82b6c190e0c270f138329c7e0608c70f728554c3ee20ae30bc685b0c51613043920882a9c15b62c830ae74de0e52062d831ac189044134e1ddb0b5d8a60a5b0731831ac1c5b1c11b61f3b14c1c59c415e131838ae78e20c79062e83856185c8c124e0adb0b3d85bec2dd20bd89e41cbbf459070a3b0b3d85bec4e053883857187d0c2aa63c350b914fc0e18760a7b057d89c0e182234f49d81c309c3c4e0ca70b918554c15c616c29a81c30043d7208a1055c4a40e180215411081c7d6c2bb608db0eed8329c3b8e20509501c5cc47bba343d1c1e8550c627a2e7d14014e00e2a1a0ca29401c7ffc2b9e0ac30f8f8783477fa293d1afe4eff6180216c71d9e8236c3f820afb0eec4d7f61802159d0fee89bf43f821dd90b7d8bbf615b60aa7102849bf6154a2051065382a9c2d4e09a7046d82b6c3db61ddb0fc38591c2f8e0bdb166285a1c2d760b35041087b9415e217a904e688b342d9a1efd063087fd413d21e1114364b9f618020aa504ce856743ffe08e10ee08573c15861f1f0f068ecf43fba0bbd149e88144194e0aa70b538269c11b60adb0f6d8776c2f8e2cc50b4385aec3dca0af104e688b343dfa0c610f3a827a414a20b8b0bc587e2c2c16090b0e8582dac163608eb0415874d42eba0b99059e826d2767b16c7046d87cec3a8e0cc7065382bc4503209cd04a94a4f67082159c989ec567415c61d950ba185af43e861553055382b6c17b60a3b0b0882082687b0aa5053c8573a707b0c010b918573c6fba1fd90ae082f626fbb0afb0b7d8236c15b616c70553890427bbb1e270a938236c3db616c714eec5a9c40a131dd85528997419ca38dd0b988f37470aa09a70eed85aec49b93cdd8b638236c3e7624dd8f3882bc271bb355d0b638236c18760a7b057d8329c2aa60ae30b748573c7b2a0bd90561830426abb0c011c2a8329c11b61f5b0a838550414e20a930542499761802385d1c2a8329c134e08db0eed87d6c2d76279c9c2ec30042d8e1dc7046d8776c3e7615db13cec5bc43de20a711e1c4ce76475a2d9d0f2b880d25b3b0aa50ace82d4c693a0a430b2185e5c4d3a1723053c858ba4d3b1e270a938236c3db61ebb1e4ec32ec55892c9d8b05826aa693b0c010af882a94716a1d6105b085d843ec21d810420832245cda3e6d1acc8b4542de21ef10f988a5b44b220ca7055385a9c3d4e08db056d87b6c13b61e7b0afd8591c2f8e1e670b3d85bec168e0ac70b4385dec57da396d19fa49fb613023bed8b058282a57db0b530f9985c4c3f860aa50ace82d4c79da16790fac8c2242e4616bd0fee87ba42dfa15d90f7282bcc3fe93ced8552856744ada172306518adb43eba376d064c8bdb62e4a1eb89bb6c7bf42b9a259504f34adb62b3a1fdd05718add42d9a1ecd0ffa495b6154a396d853c8279a52db15a7046d8329c40a13e6d9e2882d4a5cdb0b5317d6891b42d8e08db06538554c12a608e30f8987cca48db35991c36c79c42de1286d862882e6440db1f8b1fd6c742c10552fad8ad382e9c11b61edb06538271c70a923ad8600857c4154a159d0eb287d9419ca35750eb082d842ec217970f2b876041082230d0b738ba345a2a3e2d065387a9c11b609db0ffd8541c2b4e177b0fac8c224525a1d190fee82da43af21e71054287c4c5999292d98a68d0b4739a17229f16c56742aa6095312c882b8c2b4e1fdd046d82bf42af630889a16c2d4c194e0aa70f538236c15b609db0ffd8569c2cf616fb0bbd82de43e661f591db28c75416861ee89ce6c567448220ca70f538236c13b61e7b0bbd8c22429fa32cd861187a62459b1f710f668b312599b159d05a98e154194e1ea7046d8276c3e8e15a70bbd87ccc61121d190fee82d0c2e460aa30f7a827d415261e7106164c5364b220ca7055387a9c11b60adb04ed879ec2bf61ffb0f33859ec2ef60b790fac8c22476ca378d04118770c3d31378d8ace85c8c3d7216bd0f4c87ba4183a3b1496c6c329413f2172b0f958582c1216165b0ad58edd25d1b159d05a985b1c3d8e09c7046d82b6c3db6157b0653825ec3bf60ba718448554c12a60afd047187ccc3e260b730f5c87a62461b09991f0685b1c11b60a7b057d8329c2aa61ee31afa4f8366b322051065382a9c11b60adb0ffd8541c2b4e167b0b7d88fd4102e3bf50f89879c45fe93ff58a868de125feb0af1054287cc43af13bf585a987ccc67eb31d504f348fd6140a0b791db28d7d669ea09e692fac779c3d720cb90be185a6243eb0ca50ea982e2c1096160b0b858596c175635850419820943cc934f58ace877643fb216bd0b744c3d62f96082b0b058742c2cb61dab1dbacd6143cc92b758ace87ffc123a1743055e88e526aeb159d05a9880d4552a2f610f5d856ec177608db0f6d8776c3c4e09c70fd389644148616430b91491d62ffe09ff042b85e7c11fe2a951dda8e2d4756a2f609ddac3004154a0b530b7282fcc3fe61f330ad382e9c3f4e08db0f6d8776c3e7616db05dd8af12756b15bb05dd87b6c3bb609c7140a4b2d62d8e38c9046d8b222716b2ea91f624a2d62ffe09bf0b418793a7e6b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3b04dd8f8ee5ec20cf0971dc27c43aa61fff058d87c6c2c161d0b0b0d8232c12b6243b8f4e85a742ada096d1c38480ee133a161b048d8582c3a160b1b042d85d742bfa091306294b76e2b3a157b05038556417f209190b0c87f7416f215c704ed8301a75b70ca50ea987ffc3be617fd051a8d36e2cd6096b0ab58582c3a16170b0b2d8246c18b61e9d0b4e8314c12da33a891adc78343ffd3d5b990d8541a5ab717b906524d56e5d16098092adc232c2e11395b84ce8596c7cb6095a90adc30742de53e5b8b058742c2f961f1b112d85d7254b716f30f8285a6244b7080314f54f16e4e420b52962dc57c4154a0b53066187ccc2e4a1ee504e287b646f37084904c887ae27737254b0f134ae6e5d3638d499cdce9cc7c01239b8400827c42ee20b7104e88774449d5299b8b058562a63371d630b344866e197a1fdc9f4dc2c9413712e9b8400827c42c36151b0b0585c2c1416174b04258294418a20ae10b7085c443a221709057b8247c1301271b8400827c416361f1b064d8582c3a16088b05c58232c3e160c510b848244413012e1b8f8c8254c7b423c1b06534a86e3e8e321b846d8329a4437381b057c4f06e11b617c6960dc5874104626c4920dc252c7037090b0f954a06e2e12083306628ffae2c4a1e6497f5c2cf414b137eb9f2585f2a4fd709f105c585e2c2c16090b0ba5823ac2e1209b504a485ad253d70869052c4c7ae100209f10ea9820cc64c6165b0ead826042c16088b05c582b2c6a960c509275c26042d6217089475c26745c960a589075c5b843f213f6b842482de411621ff893b5c2004133a16a916354cdae133a0c5905cc878f42cd1356b8f1885dc24ad70b530bd9856cc1899316b86528798c118a09b29735c32942f72094e9335c32942f721e769535c26043f520b989135c31443a22320a9635c2004133a0aa905cc879da50d70c230a8687c8a40d708db06234feae3bf62fab856d8769a6f571f3313d5c7f74646a0ba695d5cfbcc18e933ab85528208c2e4a17230f728749c13b61e8694d5c54342ce931ab8ae287cca43571edb0b4387b925d571ddb0fd34daae3c4e09270a938236c15b61edb0f5d87eec1976332a9255c782c2a16090b0e8582bac2ed615350fba4dcae16a617430b918208c6949332b8af885cc415e20c71042482f8472571f6d04644a4ae18020b0d1b4589a94126a1e350ee382a543eaa2cf89915c33641571222b859282122785716710be64b0ae3a860bb49a15c7e9c3bb60bba9c15c5c8c16720bd89815c5c8c40570cc30f994ff2e61963a0097e5c208c2e4537cb8f7885bc43a623f6095e5c567461121f59048c893125b970aa505a985b1c3d8e09c7046d82b6c3db60afb0efd82e9c63aa1f331965c208c5ed922cb8fad85b6c11b61edb0f9d856ec558928cb848c87f7261970aa50abd85dec430a08db04ed85ca43eb61ebb055d8922a7a971d7904424b52e12d215409aa5c24442e11254b846d857ea72973a790fee4a52e11b6157a98a5c55ec11b615069f25c582c2e952e4b98858912a6c973bed13c54992e3b161f109d25c294440da0a589925cfeb418b1224b8f50826e410761edb05fd4912e3ffa175c9c25c30042f821fc106024812e16a6155304a98338c4741278b98e2820027717080104f8879842bce2a810ff34b62e133a1d530bc18210c2d6a153e98c5c200413420b991745c788418a1368b8ec385e1c11b609db0fad87aec15762c8b97b08922a69172e0b05a94922e180215f10b7887bc418e216710424824c42a81270b85a98554c12a61f6311d048c2e194e2c1119a84b42e180215f10fa882b4411122cc49885c267414b2087d05cc4b82e16e608f305e64982e12b635849d05c571417b12a0b8f4987cca6417080104f88294418a20ae10b7085c447201280b8b74820e2601708db0b634802e5da23e009ff9c27c43be209c904f08214277e7080104f88586c2a36160b0b858282c2e96084b04c085c2419c20a509f79c2a8c5de70a47056d8249a4de71f330fe18228a55e72ed106534cbce14a20c5105708855259e7160b0b2d8d61249e70cc304394e3ce194a17b90ac74c3ce2be20aa505e485f243dc937739e20824aa4ee7159d05a982b8c11c62f0091b9ca9cc5d660c45054f8aa5472e70b530aa98254c482208e305b98271c3e663a738f6d82e9a54e70ca51fd98f8cc48220bb90b638236c2af63a010b9782abc41a93fb39ed987a9c13b6177b18448786467670ca505dc82b3a7b671553120887b8c15c616c7046d829ec2af61ee90fac4bace180231d31f198554c482216c70f638236c15b6157b04638c224194216a11b99826b42d3e20d49b99c57c416a61fff1ac185e342f9a17ad106a8285c3fae159f062f87c7c3c1a32329f19c329c3d4e08db04ed87d6c2d8e36529919c30042be20b530aa9890443dc616c70f638236c15b6157b04638c224194216a11ac185e342f9a17ad106a85bdc3a3e086f12a987c7a63a722d30b638236c14f6157b065387d642aa61ee310d148b4e2b3a2411055387a9c15b609db05a385dec3eb230890a7e87f7415c615bd11a98573c552923538af882d4c175a1fad06264954e4ca62411065387a9c11b609db0fad8d94e2ef637449329c2004194a16c7046d855ec194e1f5918448e8042aa617a904f4854642e5e0c630b778d60c130a17c50b688b63448261f4504c08f4043c160b110485854ac2a713e93840083004194a1fff1f3187c7c3c1a3ce3061085604402608db0f9d855ec194e3b030fac8c2242aa63a010bd4827a42a320ca1063185cbc2dde0af104c285f142da22d8d0fa28904c13023d010f058542c1622090b0e85854ac3c5627149209c2b842a2a17a115f18294240271f5b0b638e78c6e8a177b04ed88d8a57c71ec10bc58242c19153de384f885d2c3d9633d50b844e78e63c633a30b914c78e2b3a2051055387a9c15b609db051385dec65c716c30b5e87d6279c70c011eb18236c3eb616c70aa085cc47bba1723189e88d8c13b6177b0b138dd142d8523638f53881427ac7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8b0ab58314414a20c35051a896be12422e2e9cd7c5dc416e239050fc58742c12d622ae9b57c2454146926af8ab585c2c3a952aaf9f9787f72655f2caf1157c30d4725e0a349657c7ffc2cd6096b0b058742c2e96091b10674fcbe2d8e09c7046d87b6c3c4e0ba71f008228a465f15070f424f4be3ed217e1041c4d4be13721e910aa04e4be1002177105b882b043a4209809717c23041301362f84a487a724c5f15f1055282d4c3dca33ab059287ccc10920ced0fb1821ca505f159d0f138249c11b60adb0b638581c3fba08e91c034cf3e121a0a3491e7c2a942b3a0b530fa18330c3fba16c704e38236c3db60c8705d38f80449c21f329567c567411461f231f0087c0c4f5534cf86118228a499f15f1055287aec44563f4e9067cca3c3d393f4f860087d6c3ef615fb0aa0833646a05334f8af882a9416521f2904244d53e15b21fd892a7c20043ffe160d1e3d4c53e154a1e3b0a9d8236c13b615a70f438a13a549f159d0ec187f74789f300b0fe34b13e773609b89a27c308c1371244f849283212709f1f35047a4a13e7c021ee49827cde3c1039204f8b0d8df9c5f1f160b058d4de3e3ffe0a0d062a830d2571f1f15041a4ce3e1456088b0eb54f63e154a0b530ad38799c7c021f330fe1830743a4a16f29747c2a942d8a08b106024ea3e16a63e0113794ca3e480a169c9147c7ffc2f363717042d4d23e18a60a5306098a23e2cc608329847c5bc45f2a33809f87cf80477012f0f8f9d856ec174e08f11f0087ccc10e21d25042485b145375250f8b638771c11b61ddb13ea4843e2b3a0b5305218590c3e45260f846d87f6a741f096d15d84a83e100209f10652826743aa61fff0aa68b3dc11020c810b30879843f220b8b0bc587e2c1096160b04858742c2e160b1b0b2d8766c12d6085b0a8d8e1ec3d3a169d0bae829b412da15fd0419859cc7dad2cf78400827c4194a099d0fff8f25c150216810580820247f6e169d0b0d8246c2a36160b0e8585c2c2b16162b049582c6c12d6085b04258e1ec2eba08d90afe830d412fa167d063e8315418a617a50f52831442c721f109fdbc3294133a1d530fff8c2dc3d3a161b0f0d8246c2c16090b0e858306c16361d9b04b58216c70f6175d0afe830d4146a167d062a8785418a61f93040e85e142ea61762985bc3294133a1d530fff829b412da20d7048a82ad4786e15fd0bae82c6c2e361f1b0b058242c3a160b8b0ec58256c14a21f91041982ee417da1f109e1bc267459ae0c3515eb85d741636171b0b058242c17160a6b0fc885dd42aa92bd78652826742cfa0c55176b85e2c3f16090b0e858766c10b63ed79ff38314a5daf0ca5052887e442f4a0bb9062987c445336179a966bc329412d6237b0e8585e943f160a50906bc3294133a1d530fff8ce5c146a237b0b35879ac12d6156b0bd287a943b0a1f850bc28582c12161d0b0b858562c1796162b04958596c3b361f8b062d820cc18a20bed0b39825cc11b21f110fc9858e42ec61d9d060c4ce5e133a1d530fff857f42ffa175d058d85c6c3e36160b04858742c2cd60a6b04ad85f5410660bed0aaa4f25e1002099d0fff8b8ec5a2e15e50ef285f542cd6096b1b8bc582c3a16091b0f4e85a74462f156d04b68df1a5a2f0ca504ce87ffc6bce37e70f4e85a7414da156d04b68df1c2c16166b0acd85e6c70f6175d0afe828d4186a15150b3e8b5ec7fcf1f9317f3c5e142ec537e78400826742c36091b0b058742c1416096b153d4d79e100209f10652826743aa617ff0fff832a4155216a90f548239c2eae16f70afb8283c2a1e170f0647824042e02085d0b2e8cc9c6b4e169d0b0d8786c1236151b0b058242c3a16170b0ba5831ac19d6099b047587a6c12d6085b0425828d4186a1555174d85e9417720c53052988e9c574e1f910eba85c442e12156d1404856d2574f08b505c882bd2474f1d530bff829cc2b8535a784f887ffc514e1e9d0b0d8246c2a36160b0e8585c2c2e960c6b04b58212c186a15550bf685dd441d617089453c7ffc2ada096d1be38582c1716166b11e38ac9e156a0a349993c27c4154a1d530fff827f418061e770b3c8ad1c14da156d04b687fdc4d8e37c70b0582e2c2cd6161b11e38e354156a17d50aaa829ac12161f4b0f2d8e1c26f8f09f10ea987ffc2e96165b1c3848f1e13e20ca50fff829443f220bb904e485c2466b21f4b05f68242c4c9526c7865287ffc2d3a161b048d8546c2c161d0b0b85831ac12d6084b0abb879d42aaa17d5055a8d7ec14a12b4786528754c2ffe1fff0f4e8586c3c36091b0a8d8582c12161d0b0b858592c2e9608ab0635833ac2dd6099b0b2d85d6c14961f2b0475877ac3d360b5b0aa5825ac10962e450abb8f01c2faa1555174d826943b4a17a505dc8a81c4c0e16e105c88f78c490e1e8d0b3182e4c10661d430eb9855d4436124878ea985ffc460e08330ea185ad42aea1d7305c98584c15f2356b0bd848c1e3aa617ff0ba98570c15ea0cb504d98c5ac17261e310b0285dc42f6126078fc8875d43d692a0784f887ffc6a8a28a49e03c78546ff61ff69a03c281c5bb638078ef183012500f09f10528831442dc209c90b844dfee13e22dfb0528831442dc217090588897ea5bf70ca51afdc2ee44bf70b770f968ff2a53f73e0106118b16c2e453efb8b2a830d25df71d530fff82c6c3e36160b0e858586c12b61e9d0b4e825b47c4138fb8652826745cf617a51cdd85d742bfa237b061a828d42a2a2d7a91bdc754c69b61ffe96bdc2004133a09550b3e8260418a60a0b0b0585e6a5cf7080104ce881ec60f62a7b9c3d85d742bfa3c7b861a828d412aa151504c04e1ee122a17fd051a4c1ee71f21ffe903dc7ffc1416150b0b058742c1716161b046589de24777080104ce857943bca211906274e6ee122a3ada94ddc2a942d8e09c7046d87b6c190e15bb1d5dcbd843dc92abb8400826743ffe0a6d0f0a886c43d3a0be50e9a8586c2c160b6a9f9dc567416a60cbd0ad982f8a767715a70fd38236c3bb61f3b05dd8f8ea6a7715fb0efd8236c15b6) (ReplayFast.packedGroup 6 0xaa2bb70c30042b3a17230f138249c11b60adb0fad87dec2bf616c70b7d87f6410720ad9047487da413721fdd044c85502f1c333ab33b082b6c11f670e18b7d8d53aa1c3085b05295838613e21d530fff82c243fe20cd328b05dd863f420980abb0c549410916761855282d4c150e09270f72833cc2e4573619c58830aaa6c30b270eed874ea86c30ca50fff854a4aac16d618601832943ffe55618bdc8243418c25660bcb0c7cc43de159618600856743fca0c15063a5458678ca15ab0bd58242c1116081b0e8d82db43d39566184008267460f60c35051a87794f8c20aa90b6082cf474de3e6ebe30c2004133a67a1052c9a18411821fcb042e8242c10d61f14b430c32943ffe17b904868318414b2307b0415830d4146a1d0b0fc58f9bacf431fff048696e82f743090d11dd56e8618c20ca5060185ee4749553a18ff08e4aac743307b061a8f9bc14695da185528567416a6634120e0823942dca080b0bf997a841486094305b7879a417b2395f0b7d57a868b820ac3305082c5c126e0b1f066f820fc16be0a6f1f00879a42b4e0ba70bd38236c3db609db0abd82bec140e08070e7d8556417b21f31056c82fe42c320b78b050d5c843cde0abf064f876fc3cd261c11f0055c862be20b53329082d143c2e0c37052f821bc3cd20bd92190c2bec2df608db056d87d6c2d8e1d7b1ba259486ac4276210f34823bc2bae156f1f008569c174e4121846d87b6c2af616db04e38dd12ec4362212c1055886180215f10eb085d842f121e572510c7f647c025221976882beac4430c010af887d4419a21d89063b8575c7c020bf90ad38236c140d58218ace82d4cc3826fc105d18218c11de17f91caf8581adf8377c10ab78f802ef830c010f9888e7c3eb2157b0ebd85dec11b60adb04ed87fec2df61607055d820e417f208f10bf08ae5416f145c185a987c7c3e7e093f0b3787ccc3cd261c1ab408569a8383159d05a995b0414860ac33ca0858faad834ac135609e5042c7e0c9f3a605ab06f2820b5ea560c2a942b3a0b530b218250c16de17230562879a4707d74c198ef9de043cde0c970b9b879a4154a77810f3782afcc1830ac52b4087aecbe830aa517b08a18c3eb21d7b05bd8c67c15b61edb0b7d85a1c17b21f390f7258d0618020aa50ace826a42b521da90bfb823dc2ab20ac31e1f5e5062be20b532b2082514168a0b1f052f821bc3e3e1e69056182f647e7e343eab20c2a949302458105619de04162e0937066f829bc158a1e6924808789c11b61ebb0fbd8bd84154a09270a938749c15b61edb04ed85bec16f61e8705ec855643dca1d39056c5de06180215f1055285674bb021f510668826243b1215d70562879a47e7e303eaec0c57c4d30217890bf3879a47e7e315ea2c0c557c3e2e1d3734c0dc404a30149818f9f82b0c63bd51818ace99a043e860ac30fee859bc2d8e1e692b40c236c5f7d6681b940855bc127e1e6917df8236c56bd72818552856749102166f0562879a43e622fbf046d87d642d8e1d7b0fee82b6c3bc62bd4a440c2a94aa0267010ae29fc028103087105425fc0616a628630fac855ec11b615a71b4059c062b3a2fbf046d87d6c2d8e15a70fee8dd143af60b7b18cf82b6c3db60c670a938dcaaaa03159d0ab487f742d8e08db0f13924062a1a0aa2b880c2a942b3a1edd117f825a43cd2156f0b3782b0c57fe15c50bb69280411b61e271bdf52806180215f10fad87aec3ef616c70aa08bd846e8a28630ebd85dec2f860adb04ed82b642df60c67055d8c75410e625a90ff087e3410921fb104784affe18020b5310ff855041632286318448770c2af62ed10f99487fe16a61f5b0b6d8236c3db61e2705d38dc042e4522ff855282d4c7afe3f3f131f855bc2cde0adb066d826ec11f616fb0ed38bafc2b8a1f330ee18a18a7aff0aa505a982b0c1986093f0b3782b143e622fbf046d87aec3ff615a717b087ccc3eb21d7b05bd82b6c3db616070b4382fe43dca1d2505bc4befe2af61f589bdfc2f0c2e4527bf8fff82e2c1096160b0b8585d2c2a3620850b4e496fe3c4e1527046d87b6c3d760cbb19624bafe180215f10552820e417b217e10ff082b642a8208490be18246415220b25162785c8a7e7f0c010af882a9416a60ac50f34898fc15b608fb0b7d820e417b21d6105a282b642f8609190b918c5142ab1263f8ace875ec124e15590a7e85c8a787f0ac5141f875ea687f2b5f121fc236c15f5383f84938a0fe7e8a0bd8981fc2fe4140e16070f038236c15b61edb0fbd85b1c2b4e09270f7d8299c3fba0bd91b9582b6263bf0aa50ace82d4c174608630f2b823bc158a1e690bfc8281c2c0e1e07046d82b6c3db61f7b0ebd8249c3df6155905ec8e0ac15b12b5f8ace85b1c3fba09950ef1876f4178e395f856d875ec3eb1315f8600857c4154a159d056287cc4505e3f9f0eb085d843fb20afb0f7d8236c3db616c70f038e01c3fb93f9f8fac875ec633e0adb154f8319c673f176d1cb248e7e3eb616db046d87b6c15f634070a7d8ea7a633f157b0ebd8236c15b61f7b0b7d8ea7e15b20bd8954fc567416a63407046d85b1c2b4e1fdd0f9987d0c5f95309f84ce8754c2f06084304da4dc7e133a1d530ad182232563f0aa50ace87d0c1586155f045f858fc3fba0c0b0b9688352423f0ce10b844f87e2d3a17ed0ef6855524c3f321f04f84e87e13e20a4904f04c87e139217750f884f07e3ffe1f8b048d8ede2483f15f1042482a4449dd301f85528afbc11b60afb0f13820e411ca172295f7c57c4154a1ebb0ad3821247c0209c50b91820e463df3f450493487be124209809f77c27c43ffe1e9d0b4e8252446f209e10ba58582c2d152cef8f4e8e5bc2d3924ef8af882a942b3a1f5b0f5d857ec2d8e0849164287f74164a17c304dc48dbe133a1d530f518268c10a5256f918b87ffa72df1fff0f36859b46f8d216f855a87a727cdf0801103d831444b5e0a509d37c7c542f16090b0435489be3ffe090d10378d1be1416150b0b058742c11962e049037c2004735e154b0ea58742c2e16)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edb0b6382decbd93374505175bb26180215f119a78ee143ca2165129c882122b5931f5b0b6d8236c3db61e2705d38de128593688916648236c2b4e37850a9387b6c16f644c99844904243eb158c98f1390322d1930c011d1a85672e1931fff0606827b4113940c986519442415455f498600856743c4e1527046d87b6c3eb616c705c3824d43c6a0c95054a87f7411aa1540bea4c328c4d020aa2b6a4d6e2416a54d49b0a482a8c3c4e152719b88236c3db63f2f0ad385a9cfd115149908f82602c29320610ba18230ca3c20ca2b724c7ffc14da1e0d140382272cc93090f044793fc44ed55a49920d85be2d49360490ace529262b3a1f5b0aed91a4411b61ddb0f138329c3b8e0ca30aa99fe2412a544498ace8554c12a6558905c387b6c2a4e6049865182a8cff131f7d10cd57e2618021fc1059882fe2ef130c01184487d643ad216a10aa056e262d8e09c7046d87b6c3c4e0ca705d38328c1546155304a99d6262b6628a0aac4c5674126a4a890f1a5e62618021ea704d38cbc413b61ddb0bc385aec76e17e898ace82d4c2aa6528904a95da262b3a1d870653824d43c6a155304a992a263d7a1cfd0fee54a262dc60ce3174850a262b3a0b530f898324c77214c8984008316414b217e90fd482602f1130ca3248482a8ad1131f5b0aed8236c3bb61dc716645022616a61fff048e9d82419460aa31cb98329c154e08db056d85b1c2b4e0b4705638de144ee6164d0bd985bb2da1323ad1c5a53426ec120ca31cb98329c11b616c70ad38ee02d2131edb14ee5242619861f4328f0544261186174328f0504261802159d0eb482da451094e098af4858e2ec132061168a8cdc47e5d46098ace8569c174e08db0f6d8789c138e35a1055150826133a1d530fff82acc14c65510ba04c26743aa617cb06158582c2e160b1b0b2d8316c10660a5306298298c3c26175cb7f8c208c15714ff1987a83292efe3175d041987c6c3a16095abdf8c26742c365711048d52fc61002099d0ea987ffcce625cf10eae87a8c2b460c570bdb85e7414ba236f264885e6c3f36085b052c831642c16090b0e858282c2e961e8b0ae5877ac3f161dab048d9cb44b5a21e6d05368260413c21e210bc8573c6100209f10652826743aa61fff28b885a042aa20b510ba88780484e2179b0fcd8316c2c16090b0b8582c6c2cb6175b0ae587cac3bd60c2b0ab58296418b262710ec685634167a166d0bae859a41066097d0f3e829f42df20c350b52854743ae551718400827c4b8e216610f308580484e2085b0e859e442cce30ca504ce85d7410d20cc50f3282894104a0a18b138c258c6335427185298258cc0615c7184ce9c4c4d0e2160b0be585e6c18b20c530f3e96342d0e31d53050585d2c2dd60b1b0b2d9eac4ef620a533b988a23aef63080104ce87ffc3f36085b062d8242c3a16170b0f45877ac3f16091b06158327414b20c5920d88260410321e2121a885d7412c60b3d05c68e87c2f2141b184008754c3ffe0cc10b6082634171a088d0b318f882f563080104f883294133a1d530fff879b42cda1709041985894ee621f9b042d8316c12161d0b0b8582aac3b560c2b0f328296418b20cc504349bcc63f5250910bae5dcc618a60c132c6859cc6194a1d530fff8223c4ed617cb0fe5820ac1856160b04858742c2e16165b0555876ac12360c5b06298294c2cc61d6320e85c4c6100209f10652826743aa61fff0af285f9417be15010fce980c42f361f9b042d8316c2c16090b0e8585c2c2e96165b0ae5877ac3b560c2b052c859a43ac61d8d0f468592411f2166d29a8580c6194a1d530fff8314c14a616630eb19b7442cd20a590be587f2c1056160b04858742c2cb60aab0ed58246c83a16dd186528754c3ffe09cb0ae58772c2c16090b0e858596c2b561e1b0b559074610661e730b3987994193a1e6d066255b46167a0c692368c20d4f5a30b2104c056b4610020cc10b6087632e5a3080104f8832943ffe0c9d0ac687a34158216690be8823e42e1215c90f325634613e20ca504ce8754c3ffe0a5326288258c2cc61d630f3685d7416361f1b0b058742c195609ab04658256c503553518b848ffac1065435184f8826743ffe0a6d262885e6c3f360c5b052d88a3c2c16090b0b858222c181a0a0b0ba582dac16360a4b0475877ac18560b4b11cd874d42eba0a5904348258c167a093d063482e343b6a0a49041853146133a1d530fff8314c14a609630b3185d7416361f1b0b058742c2c36095b19d483272df231d530be5830ac2c16170b0b2d8316c10660c13062952e462a1a153eb9c8c2954186953918af0822442a8143918b069f6463c2a21b0aec8c2c8464956d918fff82434c74175918f5d8abc42b760bbb0f6d8776c138e1fa727485c6463f4e3784a8c8c7ffc14da160d0f4e5fa463ffe090d103d5ba4616221708a748cf2046f0976918fbd857ec645566918598855028d231f5b0aed8236c3bb61e270ee38f204154562918486830d285231fff0f46876343cda0830a648c26742f960c2b0b0585c2c16360c5b11b785d7291230a5339b082962a123081904c0582462cfa0834a048c26743d3e1f9f1e32826ac3b5657118b058742c1636082b042d9ac462eba0c593988c79f418a5531184f8826743aa61fff0ad6876b42f7e1e7f2a88c32742eba451197c78586af2231f8b0bc856446555e159cb488c7ffc2ebe0adf05ef9ee84187d4111af088564c17995e118ab885f32dc2309f1065285d2c12561709061282c4412715a118af887ffc123a1fb5063a87d2415d942118e858542af823205504a5570462e9229aab608c30043c4e0927046d82b6c3eb616fb1e9785502d0230b530fff8247418ea1fb50ff0876cc15d95fe1860085674182a083f2cb08aeac40160c46bdf0c7b6c3df55be18bf085502d7c31fe1046452f8616a61fe106769e3843e6543e1865885502fbc315f1055282d4c164a1725042487ccc2a621fe1067682322d3c30ba70f6d8bdc447e151e18ace82d4c3f860bc31bd557b86154217f4b770c7f6463de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96b0425828d411820a50ae82c2004194a099d3b0282194db22307b05c587e2ca7920c350b058742c2e2a16c1058d820ac2eba097d0fcc5d81610025a0529e4823042d823a4aad02c2004194a0a5136c887d042b4a0ba527f882962b80b0b8b167989efa980b080104c0940142d3e159f3c02da1e4dc72160b058d8596cb1715005840083294133a159d0ea987ffc87720bfd23dc9a1e42f061f8304218310c172e09b7043f85b4cfef20b8b0bc587e2c2c16090b0e85824ac11560b9b0475825acc9f21f950aea8248416421e550e90878e42a2616af0a868308c2a7e2d8b13f5829b42d7e0a2f0b968835471061fdd04498b86c3fde15850fe285412c9f317d50a86854fc3c2a68f98b5f923e62d5a339cb87cc5be42cd150f98fff85b842ada15b4bfbcc200413e20ca50fff8314414a21d11049085884122215110b57854341846153f0b7085c24145e174b0fa58232c2c16090b0e8585f2c2cd6161b0bf58286c3dd617d50b0a87854156a16bf0f86822743d3a081d043282334631608130bd485ab412a60ca70b538236c3db61ebb0afd85b1c2b4e16870a938bd8458b63f10b43cc27c43ffe6019058d87c6c4e36160b0e8582e2c2c36095b05288d6146c5d47b984f88754c3ffe15ad0ed685efc113a4511300c50ee6100209f10ea987ffcdc72160b058d8596c2a1a4eb92c5c856b43b5a1e3f044e8246c52ca1d0b0490825ac18694eb98ea982f4c172e09b7043f854fc85720a350f0a85afc2e5a62b9906a8bf92857308010652825ac3ad6307b0e858222c10ca1f8b051597ca2b173080104ce8d614db22307b0fc594f24186a1d0b059082554105657398bae82cf43f31473984f883294154a1d53058483114148a16450f228585c2fae0837057b8247c153e1e9f04cf87e7c10be1ff105048334c3da678190b9a9fea48c715e398b5699762dc73080105c5859acac730c510490830d28c730aa53b6c987642cbe0c0b220c970e2a4731de90a88831446ee60a38ae1cd80641636160b0b4582e2c2e56150d040082a945d8246d904e782b0c15461e2704938749c11b60adb04ed87aec3ef615a70fdd85bec3d0e2f610528823842e821f410e7c87ebc158a1ee50fec9f78415b165d9bb049b524194673c91bc25a7662b4e4609046d8224c637161d9865287ffc3be658190f328b274163576d9a30c9d362adb315db118096b228db309e105285eb66194a1fff0ef98799413561dab0b058742c1636082b042d9a06451d574d9840082674cb3256592cac8bb04aeb217cb05158582c11160b1b0eb585d74186a0a3504aa9e562aeb3080104ce8296418b275590b35825ac2c161d0b058d87e2c2eba081904c087d0414a175598400830d4146a0b213cacc2c541301595984ce87ffc14161f0b0b058222c2f96166b064d831642eba097d3148559663ffe1d15252c828ac11161d6b19e75296610020aa504ce8296418b2225b0634874f43f5e09cf0562829e415866b992fcc8582c141609810610877a4d822286b059757e66194a1fff0625826ac2bd64299041887994163a0b8cb5ccc20043ffe5d9904c08282c2c16090d214c5766610020b210a90820d44d5e0b70b2ccc7ffc121a08013a4c90a642c160a0b3d4c820ac14561d0b044587e2c3ad60c51051a830d42e2a21eebd4cc2004133a0a59062c82cf418d253c91aad50a66133a17cb0b359b26614b20b3d051a5d266133a771905058782c3e16160b04858222c171617cb0b35982a43b160c9b378cc31448a52175cbb8cc2004a632160b05c585f2cc1520a51052c87d041301531984008267418360b1b0bae9a46414b20c59040c826043e8216c129e482942d2331fff0fe5820ac1456090b0e858222c1036091b0eb582db4113a5829182751866154a1fff0516990642a5a1e2d0b2f8302c113e20d5198888144194e08db0ad38ffd2c8330aa5220cc29e4139d7819a43485c7ab033355504ce5a066133a40910e9e8294aa033378f0bae58066ab92099ca00cc20043ffe0a6d0f0a943a4845255e90b05859ac2bd6161b0acd85f54146a089d0f2a8200c3a9a098104c687a343fa20b62aaf4c267416d60b1b2d7485d7410060a350f35825ac3ad6090b0e858222c11d6091b05159672414b21d35049e85ad2b5d3080105fe8953c2caa1e6b04b5875acd052090b0e858222c103208eb048d828ac130259c9052c87d043a6a1eb4a874c2674c2d2160b050585bac16362e4526b485d7417fa254f0f35875ac1216088b0ef58766c1456098d0f468296429f20b62a6b4c267410060a350f35875ac1216088b0ef5828ac3d1a1d3d052c585a61002099d0fff859ac3ed615eb0b0d85f54146a089d0fde8200c2eba171b044d8326c1216170b04458286c13d61f0b040e8b91414aa097504c6826042e821eb4a434c3294154a1fff0f069eaa4ff5315850fc282e1415de165f0fd78302c154a09cf2dd4c29e4158a4ba98af882a9415261e7105568254c194e16a704d38236c3db61ddb0f5d85a1c2d762f61067887b942a625760b0d4c2a4c3ce21f312f54c254c194e09a7046d8776c3d7616bb1f1d5eaa6154a1fff0aa69dca4145a6ca906058597c125a35d5044f5b2a63ffe1e2d0a968227c673a165ea254c2b6463a978a9846d87b6c3bb61f3b0b6d82eec491560a9840082e2c2f965f2986288788418b14f29853687a32ee53080104ce9c0a414a20c510570924a413020a0b0f0587c2c2c16090b044585f2c2cd61d8b064d910a48a530bfd1bc78316417d21f10a494c2004133a1fff0490878843a226829040182ff42eba0b1b0b8d8582c1216166b0b0d8286c2faa081d055a822728453099d050587c2c2c16088b0b358326cb05244298bae8200c6d5d582985fe8fbead0530c5919c7830d2e053099d05c587e2ca792160b0e858245414160b1b04b585d7417fa254ebde4db524ec120ca312409cf2655e63972a9e4c267417161f8b0b058742c1636096b051a9572610060bfd0bae517262e221708bce4c77a4130159c98fff829b4e19149c98f138549c11b6) (ReplayFast.packedGroup 6 0x153f0f3a99a5414021d412b4a95b642a8209f1065287ffc856a08650f52856143f0a0b85183d87fbc15fe1d6f2f1c85afc162a17d5051a87e543b3249b522aa85a743d3a09c90f3685c243e96090b0ec5854ac2c72261ea4dac27c4154a161b0a8d8efcc2c16170b0ef88212cdc220a51062885abc145e08e10f088308c124a52b5856182b14edc142b584f8857c4154a7185060182bfcda6a161b0a8d8efcc2c16170b0664877c410966e11052885abc18460a2f065182b0cbc721e2704938236c15b61ebb0ad38561c148e084917b095d54138a4be0b69ad80d4b06a160b0ba5984d419c20a510fc58742c12d617d5289ac2c54caa9613584f89b8442e1216af06648308c19461e2704938236c15b6158705239955413e21fff054682c542faa096b0e8587e2c14a20c512baa8272418da089cac1ac20041716166b0528823042fa96035840087ffc3f2a15d522aa87844e6aa52d50ba587d2c2c16090b05c585f2c2bd60a6b05288555411c21f410ba082e64145e09e9056182a8cbc721e27049385afc11b60adb0fbd857ec2df6158705239eb548daa29ab063693a528dab4b550ace5eb56154a17d9041c82b6412ca344ea96ac27c43ffe1709066482c44139216af044e8308c18da0ca30f138249c11b60adb0ac38291ccaaa0a8d2baa829441716160b063594852aeab159d0470828bc15862bef0b3a92d562b7a1794b9aac338414a20b8b0bc58582c12160c6b0ef585554fd2a6555af1c85afa8aab09f1065287ffc678a0c5105c585e2c2c16090b0f65824ac18d60c8b0ef585554e72a0c4906709fa542d7e4c550b57824e43c7215a50acc87a742c921ec0a62ac57c4154a0b530fff8308c3d220ca30f138249c11b60adb0f5d8591c2b4e24cf0633821242fea0ac30f7687874113a1f3306368571460a1739584f883294154a1fff0b849b8443bda16af0b4e8308c3d2215a506518dc543c4e1fef046d824942e3215fb04dc5fa563ffe1e6d05e893a56113a1d4d04c655a56f52a0aa4b34ac2a94b52a7a95853c828bab52b0801065287ffcd12a0aff0ef987e14180679a52a4a8742c3f166d90aa4ac20041056096b062c82c84186968958400934542e961f4b04658582c12161d0b0b4582e2c3f56166b0b0d8286c2a16098104008294418a209210bea87c54a4ca09e0ae8ac230c19da1674a68ac2004194a57e504c08282c3c160b0b0b058242c2e16168b05c585cac2cd61d8b0a95829ac16560a510628881ec11c215a505d282194c42a52158aa685552c42b09f10552830d413c21df1052487c44145e0c392652858e4158615790acc82a8c39f21e270493875bc11b60adb056287dece1c157e58af883294154a7ee50f5285614170a52390ff7875bc2d5e092506118328c3c4e1d27046d8276c3d761f7b0afd87a1c5ec21ee5056285b1419b2379abf72c2004d0ca160b04958306ca5ca0b210490878e4dcc95ae58f138549c11b61edb353254b9613e20aa50fff82474caca091b0a8d8742c2e16082b04b58212c2faa318b0528831442c2a17a90470824442a225e390b8485abc18920c2305178328c158609270e938c07c15b609db0592874a4148e0ac70f4387b9498ca1674b2b2df19418a2178b0fc58242c3a16086b04b585f543e2a52652f32db844dccb16af06118328c3c4e1527046d87b6c2d8e6a658ad385a9ce4cb0aad1a985499613e21fff0ef891192f8cb09f104889d1942e114c658ae282bb2e8cb1fff2f1c85afc88cb1e6d044e855341039686584f882a943ffe0b8b0be58586c63160a51062885ea411c21e110488854442e1216af04a48308c145e089d065182b0c3dda1e27180f8236c3a520b25043d831c4145179a584c08282c2c161fab0b358586c2f360a350f4e8294c2d1a1f14a752c20042e9608cb0b058742c2f96166b0a8583164f5a20c34a952c2004194a1f850601828d42d820a58a652c32942f8a4e08aa52c27c414a20c51067091722b14b0aa52b929a51414f20a2f041790296100274852f92de0141302150b3e129fa42ae4b0b830fdf96c942a1a1d3ead92d8894c0325525219285d2cda4a6bc4a192da894824a165b3692c54542c16166b051a55496133a161b048d8582c3a160a0b04b59c4964a9e0a35048a85d72824b080135128596c12b6160b0e8585f2c3f56166b0a859d09413016a2584f88754c3ffe3585121d588963e362e3b3e12c742c4c155c2584f88754c68e21ffeba12c200413e20ca504ce8754c3ffe0a35061a8255416420c590fcc82194167a169d0f4e85d743e362e3b0e8587c5412b63470b5e2c2004133a174b04658582c3a1617cb0b358542c3e360981300c828d4186a0955059095ce2d38b080135a29f114e58a6ec53a6285d2cad8a08cab762c20042cb6095b2b62c582c3a16166b0a8587c6c1302601939c85cb16818a74c50b2d8256c2c161d0b0b3587c6c898974c58fff8d614d18a1e9ca262d8064a18a58c58b8a828d2d18b1fff1ac28ffe42d3950c584ce98064a03140c584ce85d2c1196160b0e85859ac3e366019051a8de3c2e2a175cb5a2c2004133a161b048d8582c3a160a0b058d825acc0320a35061a8de3c14aa79458bae85c5413016945865287ffca88a0a0b0a858582c3a160b8b0b0d8232c12b67c453f48877cc6b0a09b70acf821fc15fe150d0a9f9b924d1f17c4584f88754c3ffe15ad0ed682272a88b080104f8832943aa61fff2cc29ae14e90a09813c02856b43b5a0b7f23dc822743be61f85048d9efc43a16082b3d4c5ae1610020ca50ea987ffc17a60aff0ef987e1418066d91183d9c6143f160c352ec882602b30b1d93260296a14e909718584009da1414a23a4b0fc585b043a16096b051a5da1610021f41046082964671e0a34ad42d2a14990a0a50a542c5e2c121608eb2e4292e42850b0b990f0282862b90b0ae10a8a8c27a990b0ae125c85d2163ffe5f0523dc9806416361f1b0b058742c2c3608cb04ad902166b0a7f059e0f87a72be0b080104f88754c3ffe5d050ad6876b4113a091b0a8d8742c2e16))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8f0ef987e1418064bf113b585f2c3f96082b05158582c12161d0b044585d2c2cb6086b048d875acd44a4b5d8f8a828d2e6bb7d5d0b51825fc29fe40a4beaec26743aa6688d0f518268c2b461da304e98574c2cae0877062f855fc39fe179d052e87d4c15a64fad3b2e5397694da771cbb2ec2004194a429d0ac287e14170a0a1f0eff87dbcb73a0c210500820043ffe307b3bce9ebb49f3a1e9d0f0d8546c1216170b0435877ac10962945052883144cb1a0921392653e76ff5a1ffebbcec332456620aad0549879c4bd515b9d8400827c4e33a58ed183d881ec13020b15282699674983a17092c2685d2acb3b1e1b0a8d8242c2e161deb04259c132e33b08010600856fc2d5a2b790f7187cc42aa60ca704d38236c3bb6207b0f5d85aec13022f610ea08ae5419e1429d8400827c43ffe48ed3bf690c7460f6207b04c08545415c217d5052882e2c1096160b0b8585d2c18d6151b1f0f85c22ee3b080106018294c9922179b062d8582c2e160a0b0ab594a941301431d84009fa44130209f10fff8c1ecfc3a17091df985d2c3d3a160b05c5857ac3fd60a51224682db2fc3b080104f8930742c36091b0a8d8582c3a16170b05e5822ac1056084b0528831443e821ec9058882b2485094c1d84f887ffc3d3a169d0ef685fb413920c5105c585e2c2c16090b06358206c2aaa0b6d058a85f52efdb09f1055285ffc3ffe4a6d0eff91bb42e7e7aed0488831441716084b0b0585c2c125608ab04cd8546c2d3a15c90bf685b243c0a09c3050f82a4c155a1e710a869b2342aca08793486882942b5d46edac7697eb2f5db080104f887ffc2e12174b0fa58cf142c16090b0e88824842c42161b0bf58286c119a081d0b4e563b6a3223f312fe6523b613e21fff0ef89d1b4aeda156d0f4e8546c2e16084b14a255db6100209f10fff9fa441302307b2cb687a742d3a1e6d04a4829441716178b0b058242c1836086b22b6c7c54a19a17d4acb6c27c43c36091b0a8d8242c3a16170b0ae587cac1056549504258294463161e490524856642df2336aa536c200418060a5326488316418b60b210b85855ac1869746d840082804a0da1dff06018294c99220c5b155894a92a0db1fff1df987a74ff5b1e6d2fd6c56fc2d5a6d08a7d6c3294154a1fff0ef985694174a08650eff94eb414f2092ea9d6dfd342e6a512d33969e6b413e27b8d0b0585d2c2e120911293a5e6b61002712d0ea085454ef1a15bf2056831b4dd5a160b3a265bab613e215f10ace85d2c2e120cc90b968835440a2211505538212415b616070ac382d1c895a524d0fb787b8c116270aca256c56742da215d10fb787b8ce15b2e8f04a6856f4172940ad8f3a9d13415c2160b052882dac825a178ab396c27c43ffe1df10ab690cb4925a1ee10f689f0442ee1432d8400828043cea1fff14a29ee341096160b0b858306cc49a151b3246524b61002712d9a3782602a25b422d0a8a9b8b2825b090b0e9a823ac3d696e2d8bff82b8414a20b8b0bc58582c12160b6b047587a6c3a8609b50f3a874d2845b7bcd26168582c2bd6602ca616c200413e20a0b0ba5826042e120911062885e2c12161deb3016d7f342b7e16ad37e657f36c4ea1ffeb7e6cce742b7d4fcd8fff829542fda17d51c2782272f79b080104f885ffc3ffe1df10ab6903342c160a0b05458592c11560b6b060d82604e99a16e114a285e2c3f16084b04858742c2e160a4b0b6587cac11d61e9b2a4a8546c3a92089d0b1882be42b3216050ea1943e4176a1d350aea9c32416ea554cba66c7ffc3c2a1e8d0ef58242c3cd61e1b0bea82274a19b1e55052a82072819b0b8b14a25fd362e7e5f4d8a869b232de9b08010bff8282c1516164b045582dac19d60beb04cd826042a6a5a4d0e88829546f0215c30ef485814aa9b0bb10b9059536100209f10fff979342c160a0b0ba5826042e121d110bf68a192bc9b09f10b4582e2c768a0c510a8585c443a16255aad26c7ffc10aa09ed0ba65c9363e2a17d4a926d69242ee1624d84008282c17d609810f58879541199744d840082e2c3c960a510ba085dc2b09b160b05c5857ace09b448d0528541363ffe0ce10f3682f4414a2098d139885e2aef1b1dd10bb8876344e62094abdc6c200417161e4b06288588416e1538d8400827c413920911056487d34130217eb04858782acb1b09f104a4829242b19598d8400827c43ffe0a0b0ba582fac13021e55046685d342c42152104d88747418a217090bc587e2c12161d0b0ae5877ac1056158d0be88cdaad91b0aad36a496b94d3b23784b246c20741139448d840082c542e821d8cb446d62948bea6ff4b846c21948119508d8aa99a92412a5408d865285694174a358527f88596c12b6160b0e85859ac3e36620cb586c7ffc1416150b0b058742c2c367d0d84ad87a74b84a169ca686c7a742d3a09f10ea987ffc2bda1ded15fc5a4365372232ea486c554c2c9a0aa7056d82d1a821b0a0b0f858582c111617cb0b358326cc419660d84ce879ac3ad6090b0445821ac14562feb0f8a58836133a6019214c83164186a4c0d84be85d72e81b08010b0d8246c2c161d0b050582c6c1056096b300c828d4a92a0a590b6082602dfeb08013a42977d48f727c450b0d8246c2a36160b0e8585c2c1416096b0425958e413015df5af9282002dbeb5b2523dc9f1142c362f8f2a92517d6154a099d0ea982e0c2f061f8304218310c17a60b9704db8567c10fe0b9d062e85b4cb8ea7a950400909d4e9ea161b0b058282c2e96098104f88a594a1ea354aba7ac27c4fcea6575057f885542d5e5375287a903d42e1150f5a87c85b84588140f5840085d2c1196160b0e85859ac2a16098104908308c2faa0ca30f0a955d42d7d537584f887ffc1392089d05368308c2d7e0ca32abac5ab4ec11657584f8832943ffe1df30fc28300c2d3a1e9d27528272462417e75865287ffcccea4e75857f877ccaceb7e9135c2599d618a20b8b0bc58582c121608eb287c97992a4eb16b1166a589d63c2a4f28a13ac2b8458825c84ae3ac20041802) (ReplayFast.packedGroup 6 0x77f0aff1c2004133a0ca90fb382d5c3dee1df70b078743c151e73e2a5f1c79f42eb973e3983885d2c11960ccb0b058742c2e1617cb0b358542c3e366019052c831649746175d269194242a3c73e4b0b0d5878e10e254a2a0f1c57c4154a159d24519c58c2be20aa50ace82d4c819246090f138249c2a4e08db056d87b6c2d8e0c670b5387f742dc616530f8987ccc3d8a42a33471d5d843dc948e38552856741186174328f096d8ca3461fdd0e9287c4c3d8e29bb056d8259c8cc55b63855282d4c2c060c9320648789c3a4e08db04ed8569c3cce1e870f99874948cc61ee4bcb1c7aeca64608db0b0196322e2c70b030fee9328c2d8e1ec5046d87b9410ce1525215182122ccc7206b0b635198e2be20aa504b285b142de61e1d04245498e3c4e1fa71d475098e2be20aa50f138249c11b60adb0f5d87dec2df60849056c827143fb148638f628ce7ae0c709c5041c5418e2f6a0bf4b031c2bec2df608db056d85b1c124e492305e18228acf47099d29d192e8c2eba4d230b3452e8e100256d104ce54e8e1002395b0fd494242fb471ff305f987ccadb470aa50f7287fe4160a0b78b2d1c56743fba3c4f0ac15668e2f520838b4d1c7b0c184609390af35468e2b3a0b530ba18230c6f555ea38af887aec3ff615070424875e4810146a38e8587c6cc0315aa385a987ccc3fc60b130b2954a8e3c3a3d14b151c7ccc854708c30671833b410e56ca3861182b62994751e12c885d28e5ec208f0aa51c7874145164a385a9821ec2b4e0a290f0e87cca91470c870f438236c13b616c70e939248abe470ca50be2857a43cca4ff1062c826ac5f1e6018ad91c59443ca20c910af085502a6471ebb0add8236c3db61e2704e39248a9a47080104ce830ac2ad60c59052c825f42d820834a491c567481920b030fee5848e13e20ca50ea9820cc16da1e730aa487992ac47080104ce8300c97e275c32ee19108c14b20c590e9e831a414a6179b062d8582c2e160a0b0ab591b42884709f106528754c3ffe17cb0fe5820ac1856160b04858742c2e16165b040d876ac12360c5b05298314c14c608330b39879cc193a1e650aa482db2bb87099d059e854f4912175c384ce9efc4e9860c5939619870c103266430bae8be3c3f5561c384008267496860981050587c2c2c16088b0fd585e6c19361f150629982442eb972c384ce859ac2ad6160b0b8582c6c18b673110bae5d30e13e20ca50ea987ffc2f96082b0615932442c161d0b0b859be4418361dab062d85d4c14a6740933a1c5acc15661e65064e8572410394b4384ce9350c14b20c2b264885c2c3cfa0c5b06295350e1002099d0fd485b04106a097d0bae82c6c2e36160b04858566c2f360a6b05298314c2aaa176305a690822cc870801050082c84571d5a43849c856bad4870ca50552826743aa667030f798302c90861d5d05ae87a8c13a617b70bce829743bfe1f85272e5210e133a1d5337c1825742aba0bd30b5b959d2df077a8327419a444b7061f3706079d034f8895b8384008267487061d57048082174a9b943838400827c4133a40a50f0082fc414ee0c0325f8931f48cfa166b0ab5875ac2c16170b044582c6c18b60a2b358853a0e194a1f85061f829dc3d1e6ff4bd41c329485061f8505bf830fc14ee1e8f2d9250a0e1002099d3c41857943bca175f061f85f541806237abc41d220c3e6e0c0f36fa5220e10026f033f818755c120254dcbf81d6c94541e0a76b781c267410ba39bb053b96c92ce07080104f883294b7ba0a810b40825442aa21d5105a885d4412120b670feb822dc2d6e1eb70bdb87edc3c020b0105f882024e11a099d0ea987ffce6fa4003059b9c00ceffa1d9d040190a64e27a0915051a8582c3a161d6b05e582c6c2cb616ab0ed58246c11161e9d0515825b414b20c593338820cae0070ca50fc2970f414ed40038fff9464414da1e1510e08786aeffb1d530fff8a83c14ee51fd05fe980641636171b0f8d8bbec2c16090b0e85859ac2c360a6b04ad87a742d3a096d041982fb42aaa7b7d0bea547f6133a1fff3a7e859ac12d61d6b0b058742c1116158b0f5582c6c2cb61f8b048d828ac2eba1e9d0b4e83164d07a0be90f8883142e9fb099d0fff828d4186a1f953dbe8582c11560b1b0bae825f42cfa0c590482820ac3bae1d0b36de8246c3dda169cbdbec7ffc1716161b10b782942e6fb0ca504ce87ffc2a6e407d053b87e1418064bf1263e9efc43d3a169d233e859ac2ad61d6b33068582c2e16088b058d8596c18b60a2b0bae9b1f440d1467d84ce828d4186a1f150fd5821ac2c16090b058d87f2c2eba6c7d84be8316298fb099d0fff9c4f43a16091b0f4e904f414a60c5b0b85830ac2ad66c98a03ec3294927a0a8d28de856143bae1fff22de85a743dda0aad0549879c412a60ca7046d8251c3e8e0c8d0fe65b6f6155a0a930f38830b4cb7b2a1b04a9516f63c36151b048585c2c3d16084b236c546f6133a1fff3a9e94af43d3a161b048d8546c2c161d0b0b858562c1636082b04b58212cde3152bd8fff859b4133a1d530fff9f4f42eba633d0b058562c1156165b04199dcf42d3a091b0a8d8742c2e16082b04b58212c8a520c50bb9ec2a943aa615730b39878142a1a0aad0eeb9b23419ca2834b19ec5f2c2cd6620cbe9ec2c6c2c16168b05c591b62ea7b08030e8a9c4f4a7921d0b05288262c13c1493db21e82cdae27b099d0415825acd931413d84ce8754c2a7a0ab3051a82db43cd6090b040d518f62c361e1b048d8582c12161d0b058d821ac12d6601925ae570f6194a158505c28775c95ba09d6b21ec2a942a1a5e39053c82b5ad07b0ca50ea987ffc6f1e0c5505f6825acd05208330e8582fa43fd21eb30ed5878943cc95bdd840082674cbba15e50ef285d7c15be0bdf2eeec5f542cd6160b0b2d8d61460f565dd840083294133a735d047385d5c2dee0c0f05078243c111e0901042e95374e5ba158505c2853dc3eee0aa52dd4855da95bb16ad30d45cb763ffe276b0be5820ac2c161d0b0ba58596c12364084aa6ec32943ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9d0b4e9fe2ca322096d044b820cc184615ed0b968835471061fdd05de855544c09422b865285c5c17721ee70af39d0ae1586542b8a869954c3fc217e12169560ae2e1a7d132359520ae194a1fff05739c72c3c5a17b92fe5d1f2c3f216fcb8ea987ffc3d3a169d0b368aec28f970ca504ce82e2c2f161f8b29e48582c12161d0b0e8a82c6c2b96082b04b585d74c0320c3504be831643f320b850b345c72e112e172d27655872e2cb6095b0b058742c3e36633ca765c32942b3a339d04fe82c0c2c061fdd0b638271c11b61edb0ea38789c194e0ba7292585ee4a09635850f3a99d2c194a1fff042897e2c109653c905c285c2c2c2a0be70a8d87b8c3e627b0b0f4e59d2e3aa60b530fff874b42c5a085105c587e2c1096160b0e8585c2c2c961d2b04558306c1056151b0ed89852c3e660c730419820746941614b86528754c116608e304198794c10260a930ff385614104a0a5910fa878143ef20978a925c5c5c2a1a2d5b042882e2c2c16092b242587b0ca3c20c231dc58238c15261e52a425c228ce0970ac30f735412e2cb6160b05c587e42ff1735852ec557e2e194a099d0bdc8214417161f8b29e48582c3a160915058d820ac12d6175d300c9b1f418695d8b8ea987ffc3d3a3a0f0b4e5562e1802159d05a998a2cae1608db0b638f8b4154e1ea7056d8276c2cf60b47051385dec3eb244c90b5e85b0c3dd208e30bd982f043f82094cb145c300416a63e3306618254c7c5a16c70f638271c11b60adb0f6d855ec7ac61e47042382e9c2eb216a1045082cd43e6617730ffa55c2e194e69f304718554af6170c6d04a656c2eaee61d913af982664194a1fff0a9485ee418c2560b28f991ce42be20b5319ce825142a8a1d4505a285bdc3a3e169f0acf8317c15120a33161a8ed947d45560b8af882d4c175a17ad0fd685ccc7bba0ca30617856746fba500b046d87d1c2d8e24110b5387b6c2a4e0aa30fa187f743efa08fd1ef25402e18020aa50f9d8751c194e24110f638271c15b61edb0463853ecdbe615410b98829343de21fc10ee087d94d9461dd8b6f9c59c415aa17ccbaf9c32943ffe7ef30aa7854a4a5e60c2eb4f9c56742af60c271971547ce142e7bc90f73507ce2d360a02bf79d3424194a1fff0427854a4a5e615ceb379c567448221fdd0f53853f413b6177b0bac54bce2b3a3e330aa98254c9ee616c7046d855ec3c4e17590fac82a8c194614fd04b482b0c3d862701061088dcafee716470efa57dce3f820bc1052653dced49231451ba255dce3eb615db046d8776c3c4e0ca70ee38ce52e6e7080104ce9806444b60a59379883162dae7090d37fa535ce2be20b5305d687eb42ade1ee32486565ce66220ca2b4b9c8d6c65e549738a8d9a892e2e752730fff545ce3e36085b3539505ce3d7615bb05dd8236c3db61ddb0f138271c3f4e3f0ebd39c5b6c67362df8b539d606414a54a7386008db842be152738b069b7d2c4e71da13bb0509ce133a1d53058d8596cc2654c738ea987ffc1416150b0b058742c13561feb0b0d85e6c12b60a532fd98314aff6767b3055257ece14c6096304199848c2ce60c9cb3d9c29e43aed47b38552823947c02522105ec52ece154a0c2322d98228c3c4e0927046d82b6c2bf616fb055c8259417b145b3855282d947c023fab055c526cefe0a1ffeb8d9c23c43a0a1ff8b0d9c2d4ccd661f3304938230c15b60a470fda55ace3f86215ab359df52416a546b3ad6498acc11b61e3b0f139bb2468563784b159c7aec2b4e6ec929b08de12d9671e8724518276c2c061d272064512ce55e208a2bc59c798ca26558b385528230c90c548b38f9d832ec11b61edb0b638569c2a4e64331f8753cce180215310ffc82fe411e23f3b0eb487db42a8208c90f909418ac6670aa517b08a6ec491616c5066682b342fea08f105989e0caf26715f1055287b94150a16c519c0544ce2ac6613384198304c2eb97e3384ce85ff42bfa175ca719c25c4498176338fe087ba2ac670c473f898291a8c670c0105f0833b4119217c114d55c8ce2be20b530579830a411497c338af882d2410216c338aed8b7e43bb61dc73219c567412064312bc19c30042be209c70ee387b6c3bb615bb0aed855042d220848b7e9c30042be20aa50ace82d4c3c4e0927046d82b6c3eb61fdb0f5d87dec2c8e16c70ad385bec2a820849056c9c74c17861fc30fee87ccc2ad23a0ab8e9c3004154a0b53336987d9412ca15c50f999928c3c3a5ee0b369c57c42b3a0bd90ab48b2143fba16d50bfa87f243d4142d38600857c4154a0c2328698789c11b61f5b0f5d857ec2a8208490b48878647d3550d38f918240c559d40d385529954c16ca08e51f0093c4c2b4e1da705d387e9c184608db056d87b6c3bb63f2f057d877ec2db60bbb041c98a4c590a09b8b2a9d394cf6264b13045182a8c11b609c7061187c0c15f61edb28f0853ec89514e53860082a942b3a0b530f138249c11b60adb0fad87aec3ef615fb0b2385b1c2b4e1e670fdd85bec2b0e0a4706339924cf5265993061194e4c107209690ab48b2142a821fdd120f826e41206172525f087ccc2cea087335f0821342f2953938af882a9416a6096504e28571410921f333251878742de61dcd0bfa5664e1802159d05a982b6484c631d50bec87ccc12d215690fe1878742a821fdd0b6a85fd2f5270c01314982b6484c617d90b488b52ac5270c010af882a943d2209910aa08212412d27062b249c3004154a1d650fb287f6410720ad904b48b2141846352ebf89c236c15b609273d8953c4e7c0269132b89c5e9c15b209db0e7d5ec4e2d8e15a71f0092c4e2b3a08a30551855f486271f030fee5f44e2d8e09c70ee38236c3db61ddb0f1d856ec2bb66ec8ac89c90fc2d8d6913855282394944171138afd87ae2a2271fc1236a5844e180215f1055282d4c138a15c5042487cccc9461e1d29518328454b56a1385529f68c16a572138af882a9416a60b250b92821243d760bbb046d8776c3c4e1fa710158228ab027099d0ea98294c18a615630f318584c1226) (ReplayFast.packedGroup 6 0x23cf0424831242e126ffb04c08282c2c160b8b0be58294414b208e12cd15bfeea92a09110e8587e2c18a167fb8652939d43ffd7bfb855285ffc2b720ae531fd95a543efd63fb855285ffc8bf60ca90f7b877dc3e1e167937fa825da8bf70aa5247d859e414f27efb0ea987f4c181e175f31bd5fbeec8324efb237d5bbeedfea154ea77dc2004133a15e50ef2977728df70ca52edd90bec2b4a0ba5043299924811a158ea17dc2004133a68fb055485aa43cee65dd04fe913ee3f3278fb8be59376c105568fbb7fa8563a91f70aa50bff85c3c173e15df37fa85d3c18f21e2ea7bdc2ab48fb5777b8fac904242eb1677b84ce988943c2a2abb0bea830f4ad75737b8ba58596ce989637bb7fa8253a86f70b530b968f982baf7080104ce905ece2f60a35061a8742c2caa1e550a8587c6cf289717b84658246c12b6613aa0bdc59ac12d6160b0e8585d2c2cb6091b309d599ee3ffe1e9d0b4e82fb4af756a7b858d87c6c2c161d0b0b0d8256cdf957c7b8a8588404d6196c7b8400961ec146a0b1b058a8582cdc720980ac3dc2004133a0a35061a82c543a2a098104aa85d72bf77170d37645beee2e1a7d1332195deee3a321fdcabddc5fb4518967bbad5187f728f77159d0b5e857642d856bbb848c85f0c2ab2294b3b4858eee154a0ac50f3482f62bb770ca50afb87b7c149e17b937fa596ee16a61f330bb6986cab3770ca70b53926ee11b61edb0ad38549ccd6541bb85a987d1c2b4e348b0f9953aee13e2150935d555aee3f7a175cb35dc5f2c10567abb8b058742c2e96165b048d9a892a577254f0bae58aee2ac61e6321395f2ee1416150b0b058742c2c3608cb04ad9a89289770aa50ee28c292b1771edb04035a2ee3e6e0c0f0bdf879fc16fe7c451027878fabe7715f1055282d4c12ca1d650e92854943e6608490461918ca967717590abd85dec11b609db0f5d82aec5ec21f2d139a5d4ee100e0b071ea5594ee2d5a631aa29dc2e2c1096160b0b8585d2c2cb64972a89dc742c83e5613ba68687ffa82771fff05c58212c2c16170b0ba58596c2a364d0ca31dc56742e4609b90fa18a32a9477172506118c0aaa4770a110458823228477159d0abd8329c3eb2155304a9826f45b41643b8fff878b42a5a503b341dc2a94181635d505df540ee154a7fdb2c6d82efaffb7339d3bed874badfb717a10ad082602efb73a79186588b2c6e8947dbafad9ed6af7b752b5055256f6e14a2294505708c7aae7b7099d2c0c8a3aca2e60c53062c874f497c54ddb8b058742c2e9665db848d926ca8bb7099d052c831649912086927f55c76e3aa60b530fff85f2c1056160b0e858596c6f8e091b041982a7418e60c6d127987cca95b7172d2d855cb6e2e5a7d1aa96dc2ab4591562db861182ae285b7769b06525f36e154a0ca70b538236c3db61ebb0b438eaea89b70aa53ead9636ebeb670db0fb29ed6ae1b77b5b286dc2a943aca2f6114dd88452beb71f3b0b5d8236c3bb616c70ad38269c6a617b5b99a885bc42ce236d11c988d4c2a6b708010af48544454d57d5bb70d95c6abab70aa514dd95c6c40a221150b538bd844355795b8600857c4154a1fff0f169446c3ac20b610bb08239c3a2e1e970ec082104192e6a9b20cd82664673a571b0b6387b1c2b8e08db056d8276c3e760a7b057d8281c190e0ca704bd877ec3a0e0c0733cd9ae6c3eca35f50f7187cc43ff224dd05bc5de6e15261e71054259e6e154a09650eb29fbac6be96b9b865282a943dca174536cd8205c2b0a459b12fa5b66e15261e710542833c42bf21d78a2cdc32942f8a5f230af493fc46b0a0c5923518256a833716e70b418ce72bd3769732fa687c5a9d3717132b595da6e1716084b0b0585c2c2cb60bab1dba5aa6e194a0aa53c4d85b9c2d0620d510288329c11b60bb90afd8279c3bce32cb338d5e26e194a0aa50edc8779c13ce2dcb2b8d88144194e671b046d85c9410467112ab8dc8be42b39671b85a98329c154e08db056d8569c2df631d50f9958c6e41aa21153dd55f46e2b3a339d05818580c7295751b8af88329c134e08db0eed87aec2d7608490e98833c2a237159d3b7582c0c2c061fdd370dc5b1c138e1dc7046d87b6c3bb61f3b0add8576c59154a1b855282d4c3a4a0a930f998238c3ca55c1b84f8832942f8a15e9200d9e7ac2f961f450b0585d2cdd223dd4b80dc3294104a1fc523f55006e133a4c89062c8896c9fd71f0b0ff48222c1936175ca3f5c27c43ffe17cb04158582c3a16174b060d87e2c123617090628829441292706b054e87444103979eb84008c98c9fe20a59062c87ea4f39161eb86528b98c3ffd7eeb8f7187cc4db461e52a775dbfc43e6576eb855282d4cd6d616c70f638271c2b8e6d49046d82b6c3db609db06438789c2e4e0ca704438231c2b760ba70aa38554c12a620d506468bd844e1640eb8b8982a4c40961fe305d9856cc3dca172306118229418e230b0b5b5d29ace8d54b6b8af882a943e4a1d251fb550dae2be20aa505a99a5ac12ca1725059287ccc109208e306618c292d2d715f1055282d4c3dca09c50ae28212458361f32b735ce12c1962094cbb35c282c3e16160b044585f2c19366019062c529ae3eb616db046d87b6c194e0ba71a98571ae138e1edb0add93eaae8d7211517b09deaac8d70c010ace85d643eb209190f0c8f612e0d7080104f88282c2e965148bfd5c554c12a60afd1c6253eae5ec22cb4bbd5c922c66a21f3b17689c992f7572f6116ce56eaeda925ae4b5d5c200413e21fff04408320414c216610f30825843a1215170acb858043a020c092415826642d067eab0516878b4c5720896bf55dccacb95617170f739daae158656ab8600857c42a1a79632064950accaa656d90ff085f841092284537e9572ae3aa61fff0b9a87e441716084b0b0585c2c1256165b0a8d8d614a3221e9d0b4e8225c12da08330ab9825cc1272172d19888579c56f20c232ac585c8ae6570ca50532908ac194a159d0ea987ffc3f220bb905c587e2c10961ee70af38582c3a16170b06358596c2a36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f370f518268c2b461da30bce829743ea60ad33b2e87d3afe6f6ff521eb9b234199d4f3784cc958daee6f165721eb9b2342aad47378bcd9376c10b55b3785529e4dc866e721304dc9844c3dc943378af882a943e120c4904e28c07c13c2262f0ea085ba2f26f0aa505a982b14f7b678e131519c84ac26f45d7062887844fbae75d70f8f8cbcc2e5d5637ad6b9875c2be20aa505a9900dca3ae0bad04368283c2afe43d726ab85dfc127e0c0b0a86980dc8bae7837852882384e06e48378561830bae06f0aa31779829d2c06f4adb055f500de2be20aa505a982514168a16f7062f9355c3e3e150d21eb8797c18167dd722eb92b6c193d43d7a18b9fc5afbaf0a5104708573c15866ee0baebc308c3d723b9b06515175e3ffe0b8b04258582c2e16151b16775475e95ae41d6b0ebc2f7c9df541d784ce8754c85ae1ea30ad19415c3bfe7ad72c769cd5af5af653b0adf56b5e133a095d3c5352b5e133a62d70eae9d99ac5af4efb3b3350b5ed9ae4cd72e6bd415c8cad6cd7b86b9335e3a1a417317b09935e195a33a4a26bcc02c3c4d78d78f138549c11b61edb1dd15c35e9aae50572fab822fcfeaf4357055257d5e2a1a6c3320648789c2a4e08db0f6d85b1c16f6374536469d19ae6af1dff0b9f9daac125d435785569636afaaf51a30a86958cc2ce94d578400827c457366957229d83144528a5fe6b4abc2004133a098105708545414a217d5051a82e2c82761fbd0b05831ac2aa946578400826742ffe088f048085c0410ba165d0f4785a0cf0ae445728c8878541236513b051a5115eca761ff6bc2bc2fdc832e0a51047095e1c2aed5057840083294133a1fff0ec9877ccfd22307b36539425c15521ea90447824042e02085d0b2e9c25c2e6a4197052882384e8ce0aa505619465c3eee1e6905629a25c1072591332195465e194a17853e4b5065e3ffe0b8b0bc58212c82765c050b058242c2e160c6b04358546c2aaa1e9d0b4e85f5472de1f14be4bc27c414a23eef0f0d8242c3d161f2b04f08e87c3c921cf8b44bc2a943cd260c0b84bca83c17ed5097a18b9fc5cda2e092ebf8bc7ffcfc6652a736c8828d4dc721f8b04258582c3a16170b05cd8216c2a3666170b4e50c5e133a0a5d0ece9a19ada2f099d0ea987ffcc42e09fd36c8828d417161f8b04258582c3a16170b05cd8216c2a36169d330b87a8c13461f92b30bc3294133a1d530bae975ec2a7a1f9325538294ac42f080104f8826743aa645670f518268c2b461da30bce87d4c15a651e7062882944cfce0ae114a282604bfcf0921048885f542e123e4b3dbe59f9e2e7e0ac325f385444a85615aea5f3c2004194a09810460833842e821f412cf3976842f0a1ef904299179e3e56090b0fcd5679e3b1a659d0af58f92ce08d51e7840083294154a1fff05c585e2c3f16084b0b058242c3a16170b0ba5858ac12560ceb04cd8292c2b96085b0a8d8236446de1e9d0f52821143b0a1785050f829a43ede0ac533b382604dece41c10f369c11adecf1fff1209855b4a3220a30b3b3c27c42ffe1fff06109d59c2ada51910b84856fc12224fcd259d8270c2c325a42bab3c5cfc15866c1124805159e194a099d1c7d9f8cc2eba6d91051a9b1ec2a7a1f8b2ed08742c2f0a50e0bb33c2a943de60c0b1f009fa4460f615a705d38236c3db6157b0b6d8271cc8666ca71ba29d19e133a7da7052e859743b3a1d2f3433c3294133a1d530fff857f4db220c35363d85e2c3f16084b0b3e8242c3a16170b0ecd8216c2a361f93062987a7415662fe6bed3c2004194a099d0ea987ffc125e1d2f395385c042eba7e3336c8828d4dc725d7b0fc58212c2a7a160b0e8585c2c1736085b0a8d87e4c14a6169d2553c59cc7a8972a78abb94a9e1002099d04c085d74fc6658c4b653c2c6c3e36160b0e858586c119649b2bc53c26743aa617ff0f2e85574170617830fc18210c18860b9704db8743c2b3e1edf043f87dfc29fe0b9d062e8234c2da67bfb2dc382664924e3e010ad382e9c11b61edb0abd85b6c138e64332f645249e10020ca50bff87ffcd98e77c705c587e2c1096160b0e8585c2c1416174b04b585a6c2a360981213a854fc884e70470ef982bfc1406150d0b41944d414694427865287ffc145e0ac32a23877cc3d3a1e6d0b5f93f1cc8666fc78f968e9e29f8f150d23c35df1e13e20ca50fff8314414a208e13ae3877c4a1ea0ce11df9854fc7dde0a2f0ef982b0ca88d75c784f89ab1c2e1209c90400832942ffe1fff051793e1c13020a0b103d8582c3be6168b0b358586c15360a0304f08ac9c11396ac784008232c3a16150b04c0909d42a7e578705175b31e10020ca50fff82804c18e1df3057f85a0c154a4c470fb282ab4a1b560c7bf488c1ec145e1fff35a385d2c2c160b8b0b0d8314414a260470f4e5ad1ee28e153f05619f51c18a2151136235f51e3ffe0b8b0bc58212c2c16090b0b858306c10d6151b0f4e9a91c2d39714784f89f644a1ea16bf0b848244418a20b8b0b059b8442d5e1f2d1d3c990cc7f956a4784f887ffc2a7e0ac32e23877c43cda456cae23db844d88f542b0b575311e15fe168327bd5511e15fe16832b555111e194a17ff04fe8280c2f0a56c0b823c27c4983a1708b023c200413023eef049082ad42fa94f87a13a854fcaf0f150d05619034a8f0f7a7324e490322b70f15f1065282a943a9e17b93521827f4cff6571b05818580c181616c70f638271c11b60adb0f6d82bec18f615bb0a7d82e9c5ec258873f489b64417161f8b0b058742cc90e158505c287fbc3ade748714dd85494124a08490b5783124dc217487855282b14145d648784009c614a92a0980ac43c3294154a15a504329c6149d4a7e0704b2828bc13e215f1055282d4c138a15c5042487ccc19921709287a854fc15864d070b578208c2a1a5910a683c2004a472098105058782c2c16090b05c5854ac18a24ca50f089878c3fdd7e0784008a6ec145e7c070b5782b64a472098105058582c171617cb05288296411c217a90eec5f01e100209f10af882a94164a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x799f9ead8254ab33f1ec70efa82b6c3c8d719f8ace85d0c118667baa0cfc254c85121552af4fc2d4c2bf615a727755da7e100209f10fff8a01c2e120a9d048889fb42c35729fbc6b9e222a53f1fff0f069f2ea853f099d0ea98284c3c264c9f84198298c2eb9549f84ce9e2cc3aa5449f8ea987ffc3d3a2ba90b4e5227e2e060b2304918548c3c065910bf8fcf8042b4e0ba7046d87b6c2af609c7226451c7e194a1f8f0bdc91ce2d63f3a7911658875479023a44b18fc2a942c521d650e9485ca45ec229bb0f5d826ec2b760bbb046d82b6c3db61ddb0f9d8281c3a8e0cc70fe38789c12ce08070fd39b07c15e1461f865287ffc129e1f8f0ea787d3c199e0c4f0f3b877cc2a5a5276b60fc567416a617ff0b38879c494e60b792fc482fe43ff20ce90fb4875a42bc638f32df78290c2c8608ff0b6e85c8c11461d0d0ec156fbe2b3a0b530bff87f743e66169336f783184ad66174eb6f7d5acc2ffe1eff0fcb876dc2e1e0b9f0aef87dfc2e9e17ff0fff82754dd1e152d0aff91b3c428a17350b668a062cddf1ef10af882a9416a61f3b045d832ec11b60adb0f6d87d6c3d761ffb0fa385b1c2b4e0a3b0fdd8581c168e0c670b4387b94dade5b6f0ffc92dac16f21f330a9282124897608ed06619b9aca4755b6f8ace82d4c2bc61de30f9987f743ee60af3066a830b2dadf0c010b38879c42a820b7905fc87da43a5d596f8ace82d4c1486164304a1823742dfe1ebf26d79ef3cd0de1f313e3787bc43e7608bb0b5d8236c15b61ddb0ffd8581c134e712ebe37c2a943aca2f613e6d87aec2b7608db0f6d8281c100e712eb437c329416de0b852747858bca75e0adb045d8741ccf5e081f2b879006acf5f0aa5139a875945ec2779b0add962ec3af153af8600859ec2df61fd905ec857042dd14daf865282a942e8a1f6504b2950bc16de0b8527479dabc103e27350f9d8236c3ff615072757c75e4ef3576afa2cd95c3c3d5e45db04fe980642e460b1b0f138582c11b60b8b0afd9243c18a16caf865282a942b3a0b533ae78290c2c8609430bcb856dc11ba16ff0f5f874fc18165e2f046d87cec14f60afb05038789c194e172304fe934bc3eca2735040f856149d1e40cf321782dba9a5f2ac50add87b6c100e712f0b1787f644a8617e10b745c4be3e621ee30f2987fe415260b78af17c7aec3ff6150717b0910bc3e621ee32a179b0bc3ff20b790f3882a4c19e21e530b5d8776c134d6c2f8b0382b6c117632c4aa17c2a94c85f0ac50b17510be194a0aa505b7875e4170a4e8f27e782594ef36081f2067827f467394fcfbde79033c2c5e081f0f3894b3af79f09fd300c85c8c163609270b0582b6c171616fb0528823843fb2162ebae7c3004154a69cf05208555c1816795ab4e7c30042be20aa523678302ca2361f51046882bc49d9f1f3b2fad8236c2d8e571aa367c22fc2cee7b4f05df5ab3e16a615a7150597a8aa59f15f105529e33c19e208bb065d82b6c3db61fbb0b4394e84d1c578cf8af882a943a6208490a9287b94bd1e1686a067d753c80357f4f8f5d856ec177608db0f6d8776c3c4e09c738c85ed3e2a1a35d52f275ad3e16a61f3b045d8236c15b60c672c599783aba9f0ca50fff85f2c3f96082b380d8582c12161d0b27f88206c12361f45046282db46f8e0a9caf27c30042be2159d30c7874bc15865f8f17b09ee3c3a6217310424831c4143a6b8f046d87d6c3fb6087b0f3d8591c3e8e15410b4882b543d4217f52719830b41172177d0b8282a62bf1f0aa50f5d82eecefee08db0eed85714a4c57b8fa5c78236cd71f1f3b156252e3e154a1f5b0ad39563c19e20cbb0f6d8549c751e15c526075563e180215f10552859c418e215410424827146d564c0eb0c7d05cc819215272f47c7b6c79396e8fb6b987ffa9d1f08010652826743ffe15a505d28d6149fe232630b2d8256c2ab6160b0e8585c2c1396166b0f8d9cdccc0320a59062c99e8c2e3a408f0b60831a4981a1fd4a047c2004133a09810b3482c84167a1fd4ab87c200413e20ca50be5820ace036160b0e8593fc41416174b0fc587d142e120a5106289543e12220ae104c05143e528a0a512c87c2b844e35690fa25987aea921f1e110f5c5c43e11b61edb0fad9043e19761f2d12455783e3e661e931ec75383e154a159d05a98308c2e4a72130f9987f84ba2a463325f0821cc107215bd0bca8578c2dd14c0f8ace8228c751e0c230abe85db4549e08bd04f1821cc10ce1667046d8276c3ef609fb056c8950aefef159d0f5d876ec82e608db04ed82bec3c4e1cfb04518308c2afa0ad91527822f44a854df78fff824b497e155f78af882a943dca09c5042482644c22609b8b8fbc27f48aed51f78f9899bdc89921f5b0b6d8236c3db61f3b0add9cbdacdef157b0bbd8236c13b61ebb055d9cbde5ec21ef0a97bc54342abd62f785fb82c34deed7cf78abd82dec2ef608db0f6d8276c2d8e15a70a9387a9c5ac23c5b0b915c3deb1b60aa4a87bc59ac12d6160b0e858246cb8ed6f7784008267419520aa90b549efec60f678fb05cc8b1acecce5cd6a9bbc2c6c3e3643778b058742c2c3608cb04ad9d312eaef29713e3d9a9ecb0f5457784ce87ffcc44a7cbb2a9287a742d3a256f0b05859ace2495e77983d9355adcef297133bd961eaecef099d0f0a85f5410aa0c551b8f85d74147a58ecb93bc2c6461115277b6538c1ec40f643d6be3bc32b452555c778fff82834e6f54c779f0095c4c8f6554778fff878348a760c50bc3bc7ffc121a4efab43bc26743aa60a0b0a8587c2c2c161d0b044585e6c12b60c9b2c0c8294c18a609630b31984cad76f09630bae52ede14f21d2eb9dbc305c8e721f8eb1dbdb29cf1f6473720db8742cdd6d4db7853c830baeb6f15a505d28219485b545b79b528761c2f0e08db04ed85b1c3d4e39e52224506de119665dabf5bc2b0c86421fd8b75bc32943f0a73dabb5bc236c3db616c70a938af92f56f157b24dd82dead56f0997055b855fc9e6e6efab15bddcdc996e087721eb9b2342ced4cb784ce8754c9e6e) (ReplayFast.packedGroup 6 0xa040eda0c7cdc181e175f0f3f9f114129e161b048d8582c3a160a0b058d825ada70183418b058282cdffdbd41b7ff85f53ba831fff0536878543d6a1f6b04758582c1216165b0f0d8d614a321a5419ac29c5eb8a83099d0bff8785540820a35042e8597414060a9b3d5d85a6be2830801682082673a283166b16798a5c3c2836c33394f68506d94e4f36e0a0c30042b3a0b530a869eadcb37640c969208789c124e08db056d8c2243eb216c70ad38291c3e4e1d690fe0857042ed21fdd38cf82bf4b54629ab0ed98594ba4830c010af885434f56e59bb20b990324ed5648b32b6c8789c124e1541046d82b6c61121f59065085b1c2b4e0a3b0b9d8561c148e1f27208491b54e946719f05589f0ccb821b04198d597d03a08315e50ef285f53c08377ff37ff681076902f100e020c27c43aa61fff71c0826b42b5a1dad054b87a5c3e6e0cb7060785a7c2ebe17bf0f3f878b45d82089d0b0d8246c2c161d0b050582c6c12d6d38145008253ba70347b927ff961ebc7032ec10ea987ffd33021dd3062b8595c10ee0c5f0abf878b5140281810fa76d60613e21509050b9aeabcb031fff0536878548006098d1ac28eac42bd5998184f887ffd7d0209510b048782416ce1fd7045b878b5140208d740c0cb56c18c26702df40f20041332ae8133ffada035d030a610eb38285c2d2e8a00db40ff8042be20b534300a0405ac02988105d6821b4132e1f5f043f9dffc194ab4817880824fc2a1a9d014e408a5c5b9020bb906178e804155ddc81b6539aadb39030ca50ad282e9410ca0a65216d9e0db69030801065297014a1ee5377203f974fc957e0a652b5f8d6133103c88105cb8567d1401c8818600857c4194a77ff6c00bec043ac20b610bb082e24f9ee1f59638097014a1ee5377203f974fc957e0a652f4da5c063bce09e716e58af2b8e03f101688087c5bf60315f1065282d4d140209450aa282d15ca02f1010f8f854353a028301309b9d6dcfbad8301865282ee42b9e3a010b97674062af60b7b0bbd8236c3db609db0b638549c3d4e508cf280d7014a1ee53772e9f87c7c194a407f255f8299414a215cf04709fadbe2030ca5309f87ffba203150d3d5b9b524b376b8011844604073c0215f0ff00c57c50c02ae014f00c56243b12d200d700f5805cc020b970acf821fd1401d6018b0b82a7d8c01e601bbffb6004dffdc6018622a28030c0308e70bab85bdc141e8a00cd00c2dec2d4e30895c0087d6314037cf71844bb0043eb1d201984a9f3dc3e7616bb184487d6411b61ddb0b638269d7001ec018600971ad70020ca704d38236c3bb61f5b0f5d85aec5ec21ef12def85bc370037fab0ace760063a2e1e370e8f87d7cfeadc801a3ff99ffda002214948007400618c20ae6c800e800418c21f8ed000e000418c21d4ec000ddffcdffe0c610f3b5bffedfb60800a7ffd89cc100177ff8a859f094f8f567ff8f1687ffa8fff1fff0f169f7fc2d2e0a0f054f87d7c10fe663f0aa75f7fe133a1d532d1f987fc2aba17830fc18210c188617d30acb82e5c136e159f2dc3587fe9dfe0c45050b85bdccc7e084ea77fc200413e24aff0440859843cc215090eb39a0fa95ff0ca5238f90bfc2f726a42a17fc335cc9fd7cff8fff829b4528a0ae10f4e9478ced3d64ffac7f879dc4cd66a42ac7fc32943ffe663f0b73916fc80fe513f0652856742c9e150d365990324b3764d493cb19b524c292735f30318789c124e33710aa982e3c11b60adb0f3d87dec2bf615a70f3387eec2cf61587052387c9c18ce419f0bc782614f0fe547f0ad282e946b0a61eb0b2d8563c18a20a510b058784411c2168b2d9b82b6463aa17d904de87f8aa8ff29713e3d9b29cc56d787f865282a9471e60bb90ec7957dc12ca4e0ea03fc2004194a099d0fff94ddca1ee5c05042a827b4ba7e17d5061a87454162a175d0bde892ac13021d11062885bd414ca0ceb1b20999ea8b7f08010652964fca6ee50f72e02974fc957e15a505d28219414ca3585193195afe18a21d5b0e888222c13020acb2a5252afe100209f104ce9f1ecccf675770b0d8786c1236160b04858742c2e960b6b067585bac3bd61535172296cfc2baa0c55052a85d7413020a3d2246876343f220bd122e456cfe1002099d0bea89814162a17bd04c0874446f015d3f86528785444d60a35053294644ecee459f0b0d564fe194a1fff2fa68593ca27f7cbb309fd14ecf47e09f30af985694174a0865053296f6acc7f0ca50bdc9ba3af47f6225373b568fe10020ca504ce857943bca0be50bf28245c3a2e1e37048f8747c15be1f9d06278dca414ca6a42b41fc58043a020c092415540fe154a08a90af882a9416a6339d04a2855143c2e1ee5165a9a4242d0d5bdf86508cd22d7bf0c010abd8761ced121f590bac824d43c6a1dc70fe085a8459f155df8fac85d648bbf0b693bdd5e77e2be208a53919820a43be971df8600878d4126a77893b195fb7e5ec2405eaf6fcc52c2d096edf8f23877d29dbf1cf705529997c12ca156525d45eb7ecebe156ead6fd65bcd95d6adf8af882d4c128a1d4504379ba3c96be0a2d064f87cc43dc62c350ffc95c6c60160a06ac6fd238c83c568df8f9887b8c180970df85e182a8c2e861fdd0b638236c3b0e1e35049a82d547889675fb747828b4c2bd7b5f8549879c4cb7a1fcca5afdb97c3ffd735f855283394fe9e2f60a1afc2a942dca759117b05b57e154a0b5334e785cd4cdde1ec52f075e57e154a17ff0f878302c131d715f846d8751c2c99615f8fff9597cdd1e1e2d055f5b97e3c5a6e8ea72fc59c42a81765fafa48328aacbf1f3126b95997e1526605ea32fc56742a0608830fee5a97e180215f10b638271c3b8e08db0f6d8776c3e7615bb0aed85bc43de2153105988fca2b0bf16e535098569c174e78a90fd35817ef33e779aa02fc7ab4f3117f9fadd59e222bf3f0aa50b729a7847c01779f9847857c2af3f1e1f045f95c3c8bb57b9f8400827c42cb6095b0ead8582c3a16088b05c58542c15960c5114a282944aa1e1708a2cfc582c2dd5))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec918652875e42d9e0b8542487d2462dae0c2f0a978279cae3615cf175487f3b09230acf0b679706cef361ececc48c2a95b6c2e1114048833942cf208cf0aa78213c2dce0cd778308793b01230b535788824cc3b7e08cf0b41b5f835e23e71104a887f5c116e0b37046b85a0c91f1e711d188b1444135a169704cb82adc141e0a9f0faf821fc2afe154f0b419bffca53e093f0a86980db46230c45050b8785c186e16f70e8f85a7c2b3e0c5f064f8213c2d0616ad2d859bffca53e150d0f8f71447d22216832b8d8a2d47e6a16e74e307a44712220cd7247c8793b1223d111247c8325cfeadd111ddb085cdb2223095b52a078446154aae110e8b878dc3a3e1f5f0bef8757d78220c4ed708c2a958c22095105b387f5c116e1fb7059baf04411adc6118552a28442d461657043b8317c2afe15bf5e0887d3b14230aa54e08b5044188a1617041b82a7c10be089f0fc7af0462d061679329d67046154a1d670b4b8295c15ce16791760ad603a8231fff0ec882434f7f6b0e140088793c3fee16bf065f85cdc192e0c9f0edf8a2d58282163f229da1b843f9ed8c1065760047dfc208cf042785b9c19ae72daf7f0c5a0dafc29be10f4b832dc2d3e653aebf0c567416a60ba30bd1854cc3cae0c770b2985ab455299be18af8bcf85adc20b890b569066be7c30c010af887d4411a20ad10ac485d5c136e0b81044485ab4f9ee408946f0854343a6d8de18b9a914ed0dc216d70f6baa7842d8e2661046d87d0c130e1d47066382e545031a9e185528d6645a2a0cf10eb285674184638830b9187f74198609190aac85b64c5b65e9f0efd8236c15b6098705ca8b42badc3a6e163708567cca75a6e18b7b9115b8dc316ad7d7061b87f6c20ca4fd70c57c4194a0b532d85ad38534021edb05fd85434673a09450aa287514168a0a8905198b0d476ca15cf1f19890447d263ce305dc8d40c2e5db4e18b638771c11b61ddb0abd8329c2bb6150d74708998472e6558af470c7c7d06027cbb4470d79dcf73e3584d870c3294135a0997055b8283c10fe1d7f055f8553c2d0660370b5685434127e453b06178f8cc40a216c7046d855ec74020aaf7db0c2ee4d2e5bb618b56a0403b6c31d5304ccacd8417a617d30acb85add3841b361ceb083114182e1617041b82a7c10be089f0630b71848e3d9d61dab085a5c116e0a0f0faf855fd90c1b56184008267522c20aa90b5485d9c3aae0c0f044783184194a1fff048685ee5a58272dd04fe8219489f591619760af984142e1fd70e8f8317d90c1be61ec3082a95ccc215b9053c8318415aed661048ba2983acc3092f0f73b2183ccc30ca50bdc8318568c2aa61593085a8c14ae1fb764306a986122e0a374530c5d7c17be7876d930c27c584c21609059bb7184ce05c261fa308315c2b7e735d6e30d5c6d38c309c70f6d856ec2d5a2f6117547d1869d76c860da30c298416ce1d170b2bb218348c30ca538b99889414ca601922bb7618612a21d670f1b821dd90c30c61331f6218674f2571af830c5ab4693a2ea92b8d641862b3a0b530fff82a35c74216a305d185e8c14ae1fb706478217c2fbe097f0a7f878b55f820aa5331f8233c2d0616790b298bb042d4e77ff0f6d8549d40821f3f0a8682a8c1586152ef1d0c27c4194a1d530fffb970413fa16830b0195c6c2d8e1ec704e38571c3b8e08db056d87b6c13b61ddb0f9d8789c118e15bb0aa38576df9420b0906228305c2c2e17d7041b82bdc123e0a9f0f4f87e7c3fe20a09066987b4c3f1e1e2d063085ee4121a7bfb17b0a6a843c2a4019051a8219412d63b3128c866a86194a171f495082e142b0a1faf057785434b1bd92a1b8c290434ea7a6c7b19c795d63f943099d0ea987ffdc2421d5d05ae87a8c134615a30ed18274c2ba60c570bdb821dc2afe0a5d056987d3c191a1e2d063087ffc121a0ca50fffac4842f72a72136c8881ecf1f6307b04259d5642e160c590a8d82ab42b0a169d050f87bb52e430a930f3887f334e43080104f8832942b4a086511379c6149d4ab921769085c24dff6098105058782c2c16090b05c5859ac14d60c51061a94e342aa9ed218400827c43ffe1df10f36b24842c160a0b060d966341302081d2cb682273724309f132a6877c4de9a160b6490c2e2c2bd6658d05286c4863c2a5fcd1b98828d3c2431fff6b10826b42d2e08b7050787d7c10fe154f0f16bd884cc7d8e21853293a3bec434fff17609dffbac43c62104a882d9c3fae52dae310c200413e21fff511082204190216610f308565c2c020ae70f16832943ffe17b97360688863aa61fff7a1082f4c3a9e1e2d4e10c32943ffe17b9048683184b5adf4218652b3f042b720a651735832943ffe1e2d1a7c832942f72b020cc10c2c6c3e36160b0e858586c11967d0cd810c32943ceeefc117609c7dc71e6164f05dc82b0c2a1a34cf0ec77bf063ffeafc18486b81039f831fff5de08313c129e1e774be0c78b5cf831fff04869dffda282fbc1b7ff9b1eb77831fff0f16bcf04181e175f5ae072f063ffe090d31fd7cf061002099d0fffbd7056b820aa90b54831843f3217cb04158582c3a16165b1ac282434836df5c186309e1db6b830c6125af757063ffe0a0d34e279706154aa2c10adc829e42cf209f10fff878b5a382e1c10b048235c121ab1c186309a90ba3831f8f06309cedbc3831fff5f608315c3e9e090d49606fb06100209f10fffb1b0411020c810b30879842b2e16010573b9b06121a0c612fe571b063ffedac10bdf82435b681dac1851787ffc121a77ff68a0b4b05c582214978a074b063cee92c1863096f73c5836fff22fd68b06155ac040e160c56742af676b705bd6f306b6460c00ee60d444c18019cc18600857c4154a0b53042487c9461e61f333a518330c63aa09c131dd82ac3f1831ebb2090856ebb1833a010abd82dec11b61edb0f5d857ec2d8e15a70b438549d01822f615ba0603062be20aa505a982594138a15c5042487ccc10460991231d6dd06154a0b53251d87b93ce83157b05bd8236c3db616c711626ed06dffe) (ReplayFast.packedGroup 6 0x17ff0fff878b52be1cdf1b3ff856742ffe4f7b78f8a57c790c2174f52f8c740c19061fdcc2f8c2a942b720ce554f8767c63eb61ebb3bcf7a7c6dffecbc0d4f8c7ffc9ef609fd4be07c7c62d8e3fe51b68747c618020aa50ace8302d296209e50ff282054182a0a150a8b82c5c2c6e09370afb8547c163e08df066f87b7c13be1fdf041f87e0418820cdd04ee8bb05a962e3716478827f42d061d23052794bdc2e6ac771065282a943ffe1d910630b21842f72162d0f1682d7c179ed6b10fb28bd842e527c6f0f5d8236c18760a7b057d830445015c8f1a97b879d58ee21fff40789bffcf9761e2d77b882d7b01e31fff77b882d7c3c5a77ff78807bdc756e28f7153b873dc750620ca4c7b8c329c134e08db0eed87aec2d76eb70d3b8ccb8486f5c7718516a3ec590c26fff0b56a810416bdeb719be5857c356e30aa50eb287d945ec27cdb05dd8baac86f5e371dbd88293c2d060aad443887ffdf8e2be710f1682d7c66225973055182f3c15860cc320dd8236c2af60c8706138329c12a6437b0b8982a4c3b4e0adb04bd8221c3c8e0aa506119e77c3d321ee523dd855637ce3b671294f9dffc2abe0b5f198882f3c15860aa2db38f29c4151aa0410aaf966ec2aa60bcf056182a8c124e0adb052382b1cd021ca71865282d7c6622597305518308c3e5e0bb944708ac7c179dfc71b7ff87ffdf0e21e2d05af8cb846622597321bd82a8c194e0aa7046d82b6c83760b4712b57e1c6a53e77ff0aaf82d7c65c259730fe1996eb10e30aa505a9875943eca2f613e6d87aec177609530aa98236c3bb61e270fd382a8ceb120ca2c7d8ddffc2e5a0b5edbd8f16c4194a0aa572d882ab5a7621d650fb28bd84f9b60bbb0bdc8318496be1ddb05af87e9c86f5d3b1865285ee418c24b5f05af82f3c662259736b5882a8cc0320ac3058d8557c2c160b8b06118cbcc3e5de5b18fff858b590c1c5b184fe83294154a1fff0630b21842f724b5f0516858b416be0bcf6b58875943eca2f613e37826ec2b760a6f056d87b6c170a1d070403a47443af2b851495875ac6194af2b1053782e1523a2b85104f7879c41526082d0fa38236c69c1cab1be5d93ffd48c1f2b1855287b8c158ae2b0c958dde6c13dde2b18f98879343a8e0b470ba38236c15b61ddb0ffd82a1c154e09073f757d2c6141643770a85752c614f20bceca58c567416a6b1310aee82e0c148616430f21874cc16661d970bcb87adc2b6e150f04cf85b7c3f7e1cff061983294154a1fff439882a0c2d060b4f1760b218418c217b90516878b42c5a162f053c96b7b0e631fff6a98828b43d5a16ad0f5f82434effed14164309bffc169ec5413dfd874fc2e46150d04938549c15b61edb0ac38291c158e0b7b2d08b73043eb1d53199ce87afd526217230f138549c11b61edb0fad87aec19762c8ad498c2a942b7216795ae082d3b6263f9d10541b08c4135a169704cb822dc156e0a0f054f87d7c10fe157f0ebf87ab52462a2310652aa8c4127e529f7d1885ee5b461fa31f51889e2db463154f0e86b80c3d463843171186a8c61802159d058697d24ecbe4a49386f648c63a1a45b6f118c7434c06da231a6db82a938463159d05a9b40c4174615330f2b831dc3a1a1ead0aa98329c11b61ebb3f6f650c63eb217595218c78645a95c43184388acc308631fff0f069ee7ca8ee453b1ac2ac0c3506308657ae8720c62b3a53af04de82f6360637cff0528740c6115ad7d145e8780c62b3a9d012524aaf443eb20aa70f538f8cc15b609db0b3d85e1ce3be15bd049a75f46154a15cf053c874346d4a1d870bc38236c13b616c70f539112357a36bdf18059112317a30aa561e88339414f209e70b6b93deb47a31e0d05fb70f473ba21d0d36a496b94f11209e6cee8dc3dc2dae1d0d3fcf73746194a0bb94b807d746194a1fff04f9857cc2b4a0ba5053290b6cb7b5f9d18af8a418531220a2d4cc8bd645c3a215890ec4831dc9d9e3094c8e8e38841949e1d18af882d4c3ffeb1510fc483114128a15450ea28285c3c2e16f70e8f85a7c2b3e0c5f052f82a2414660c9f0b16a33442b3a1d9106308213c2d0621031db28b0d4ccbe5b0b5c688fa4c3d86d0d10b638236c2af630890fac853f526a215cec668e0d44109e1683281f8840c76ca2c35332f96c2d11a2b8d1c1808573c2af63e33046d85b1c40a188d19f4987b0d6ea2d0d18ace88144847666f30f538236c3eba09db0f3d85dec61121f59323585da546a21e98dba8c30042b3a16c70f638236c15b60a7b0abd8329c12f630890fac8554c29fa0ae349a887ba42b0232ccc9a8c9c0412d2a3518610854345d6583518fff82434194a17b9356f82e149d1ec55104fe95c6d70a21ec70b7782b6c3a0e779ae2a8d997cb61616ef5c28980641636160b05c58543414a2ef910f8f6c5462b3a0b535f2882e8c2f4609330f2b88c2c3ca5be518af88329416a61fff51c8826b4175a17ad0fd685a5c132e0a0f054f87d7c10fe157f055f858b45d82d7910aa7a614413fa571b0b6387b1c2b8e08db056d8276c140e08c70603831842f720c2f4b9085fbc2b0a4e8f05528281416f2b8510ab787b8c158a1f310ffc6e1468036570f206766146194a5b0b3daf85fbc2b0a0c61065285ee4f5be4e8f57c895c3c8bb660195fc8c2c6c2c160b8b22877be46528a590ed7c8c5434127dcf91860087bc42de21731272f75e462d06210349c8830042d8e1ec7046d82b6c2af61d47046387d646112d3910aa085a847855d391afb983003272320511f19830bb47239d916ec8af644fa361e4edec8c5a0d1401dd91a0cd8325b3b2344db0b0b82e5c2cae0c613cad7d64612a20b670feb822dc3f6e0b377cc8a21849ef5f9918552875943eca5d5accc8c2a942b720ce50ab2829e42cf20879056b824bde922082f0617b47042dae152f0f738563c18c256950ae7ada442aeed690db48c745c4ba1d691865287ffc3f9e0acf04868f6449d9e0ca7046d87fec2a0e79610ebc85b3dd922665f05c2980643d9e0b1b0af48582cecd60b8b0be594d6c18a1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95a904b282b14138a15c50677b5d25cb92579ecad4e96a43e6266eed2d4c2a9419de579f0f38a06a43d761dbb046d8276c3e760c870e7d833c43dca1d310b988249415b23f02c0d4c57c4154a0b533c67833c476761f3b045d832ec11b60adb0f6d87dec3ff615070b7d8319c2d0e29d50f7287ccc124a1525066182b641092c831225d74aa6194a15854ce48787c3e621e7106788ecec3e7608db04ea9b57b59530ca50bff87ffc13fe08570eefb5ca329530aa52c2fae4a3495317ff5c5482edd9b121676dc54c2a942ffe80a904fb8783c161e1f0f0b478263cf2be09770b41859e581530aad4ea4602a6194a17ff0fffb1ca413fe08570bcf8777c2cfe08ff0affb5ca6155aa7290a94ae4a34e53585f055271ca7aa52215968f8adb257d92c5290b7f828fc3cbe0ccf1e52b34a43ffefd297194c78b4c8760bbf4194ce9e4c865fd29be5d9bffce3eea04105df9a0ecffb5cd29851687cb4f976bb4105df754a6194a1fff7294f56242efda529e8f885dfb8a530aa568f8859e4199db929f5f882a35e211992985d38ab84fe3da929b8af87d1b92530c050a8c90f83e253348f0ea96c4a63a8eab0905a3644a63ffe160d7714aff2382531f2d75b8604a63e5abe28ff14c2665f991be299c368e174c8663534f714cb8ecf9767e337514638a63e629629321987cb5985196298af882a9416a616c704e3b10a411b61edb0af18bc3bd45308010f0a94645a2820bd50b0d828842c1609810b7582d045c8ae580fe14c30042eb21f595214854643ad22800e614da97d4852157b0bbd8236c13b60abb6cf8690a6abbe159ce214c30042be216c704e38771c11b61edb0eed87cec140e15bb0aed823c410e20a710424855043ad22e8effe4f17250f91bfc98fff85835d7919fc98ba58232c1596160b0e858222c2f361f1b0ead9f8cc14a6f0c9062961f263ffe160d6ee46ef262b3a308922ef87d63d793f3c91838915dc5c767e32f9e4c26742e9608cb0b058742c2cd6150b0f8d8e1ecfc6652baeee4c32943ffe1529294f9bffc541d8dc984cc854a5f991b5c98f9898c7bab930c53315d8294bcb9328413567697263e367e32e2e4c54b43ffd85c98652a6724171e1785066766726194a1f8505c2833bb939315f1055282714602a0848e8e4f47c42dfd91c9f8f8b072479025f9ee0e4cda2de3e23c81150a6fb27a3e21556ef64ea02415499ec98fffb2184121a6caee764f5704ac458ec98fffbdb262a5ac860db64f47c417fdd6c9857c9179c14a5e6c984c79e57dbc91c6c98f968cb830d931f3104028281c2c0e08db056d87aec11762f6175b87cb26133a1d530f098284cefe1e2c9865285694174ad88927477f326194a1fff646487bcc3be68cc90b06a3d231993080104f885ffc3ffeff490b06b2ac42aa217510b1b822dc3d6e1db7053bb960522c1c8c98fff87835a191f0c984cea1d243aa5d0c9e064add25c1938f497fa4b2ac3819317ff6fa4876dbfe9317ff6da487e5bbe938f495ba4b47c5b6920a77655863d263ece0b5765586dd2618c22a0eeba4c7cb4602aeb70f3a4c32942f72278b31db61d2612261613264f6ed2736920ca4eda4f47c412ad9b498bdc8214417161f8b04258582c3a16170b058d8596c10b651730a8d960657a93449f06297752682e62f60cea4c764d8492ce497aa4855352b11f5498600832942b3a1fff62c4832a4135215a90fb382d5c3dee1df70b078743c151e080f0a948243590c277ff04bb9bffd408215593d5b85fdb7c934fff34e2779263ffe162d0f16a1624101dce498600832942b3a1fff0a94b47c4195209a90ad4876a417521f67067382d5c3eae1ef70efb8583c3a1e0a8f0bc0858b43c5a9e89040770926101a9448c124c7c742c36740d0b058282c9ffdec49e430832943f4a307147c48232c84224ffeca24c30042b3a1fff0aa6a56259b12c58904a0832a4135215a905d487d9c19ce0b570f7b877dc2c1e1d0f054782b74101e1e2d5bc4b762418c28f8916ad902931f130ca5063297f8b6f130aa505a9825dc2ab2157b0ebd82dec2ef608db056d87b6c13b61ebb0f838251c3e8e15a70f9385a1c2a4e1ea717b0832342aa640eb04a977626194a0b850ac293b7c11edcd898600832943ffe1e416ac4c54a5a3e19589854685cb50b12c58990acb47c30b130c010652856743ffe0ca904d4856a43b520ba90fb38339c16ae1f570f7b877dc2c1e1d0f054785e042a529e898552b242413fa168304bb875dd8112aa890fb2822a45ec217290f5d8236c18760afb12a1830443bb1aa89865282a9416a6e0890ba282b142b8a08f705c28b56c65c21f3376448236c3cce4e9af644c32943e760c870433a62242eeeeb7104dd82b6c3a0e779b0e7b9166c2f8ad889993193ffb31130b530f999bfc43bf617fb056d8276c1376156721b578226154af9090f7270226194a0aa504b2875942f720ca5055287ffd661208f705c28243418c291d15c28888d439ee1e710a9285a14ea361d0717d59286b561308db056d87aec1176eb70d984c7b8c3e6268df05038581c3c0e08db056d87b6c3d761f070ad38799c11760a8705538299c19e2436b0f299286c18e2171304527e426190e1687046d87b6c3d760cbb75b872426154a67b377b87c4262ffed1f10fcb876dc2e1e15df0eefbb82448e9fe098552831e58fe1de09855287ee4c8d5ee0984feb4024133217ff0aa6b08242ede1ee30552856742ffedbf1154a8794c112665a30f17822f4158a68df05038581c11b60adb0f5d822ec5589c2098bbca402445962a951d3c83294154a159d0bff87ffc2f720c61048693a3d70a20c1f0549879c43ca60ae30fee85df5e012a8098eb28bd845a62753af804ccb8494368008e804c5ffd80119009865285ffc170ac009c3f885d3b00130ca50bff87ffd0fe2cf910ba787cec121a17b906308236d70a21ffb0a8393abc183dc7f193a285d630fe33a79123aa97c42b39dbf1923a8e9e48cbdebf18bff826fc154a85f166f8875943eca2f613e6d8a6ec17761ddb0fd39c9942b3a) (ReplayFast.packedGroup 6 0x1edb04ed8776c3e7617bb050385c9c3c8e09670add8301c2bb62f61781cb04a43bde150d5c1cebf643ce24ca33a5187b142a62576114dd7c0e63cde81290bd7740e7bfb21e6f0bd787cb57c52150d6ea47ff663e5a51f6dfecef52414a5dfd98a869032489ae42c8d7ecc2d4ca3460a23060ea5f643ee66332cbecc57c4154a56b3233187c943a4a084905bc93ccb37b30ac3626c83294133a1d53282b85e854bb20b5d0f518268c2b46179d052e9bffc1416160b0625857ac1536179b11b787e4c2f0a44470eea90a434bb3c8d90552827f4c8661f03048185b1c138e08db0f6d82cec3e760afb06438219c2b7614fb05d3a6b64dffe96d9054685434caa6542b265187f8415b215c54e608a6eb2db3e1690ffb79b66154a1e6931dd82b1412b20ad90e9c8a6eb35b30aa50ea982d4c3ffe0a0b0f058542de962160b04858742c2d160b8b0b0d85e6c1436717b0b4e87a747fe60c6d040e831cc2ce61f330fc9857144241c4d9c44cb47c43bfec8d904fe990cdcf826fc705df723662a1ae140c46cc32943ffe1df30ad282e9410ca0a65444cb47c43bfe3263216d874bc15866fff0528823842a1a6552dbacc28b43ffec5c968f8b8ca34eb30aa50f798302c7c0215a705d38236c3db6157b0b6d8271cc86644c97f04b78242eb21f593464824bc67669d590516990eb3ab376670e97b65642aee6fff05058542c3e16160b0e858222c2f36095b064d9f8cd52b1d959865285e143b0a17aed4acc314c14a6f0c90f677c566194a0aa504ce87ffc2abaaa690ef9854b538421d4f0b3cac964177216af051782b0ca8563e010ad382e9c11b61edb0abd85b6c138e64331ba2769663ffe166b0b0d85e6c146a1e9d0b468294b64b31fff2d6b9bffc2f420a0b0a858582c3a16168b05c58586c1196169d0f4e828bc13e21fff1ff985c243cdae1690b5f711662f36364b239b7e166195a91c8dc2cc32943ffe15290fff854b4154aa0593d4aa708499ae3c815d349b86b40b30aa50ea7859e43ffe1e0d3ec885afdc2d20a2ed7ccc5ffd4d320a2d45cc832a43ece0b570f7b827dc3bee160f0f0782c3c3e1e0a8f0b47bff24ff66e6c8c5ccc5ffddb32c59906228285c3fae16f70e8f85a7c2f3e0c5f7fe4a7667a3e21e5ef6ccc5ffc14c20b6704738585c3a2e1e97042b8595dff92bec8e2ccc5ffdc3321eff0fcb876dc176e170f05cf8577c14fe167f047fb7265595215fef0ccf1725acd288997a4cbfd256d92d1c97d34b47c414ee0c3f051f859dc2efeb8a904cc85535c4d1a6998400a6a64150216816d4c6ea67a3e20a76ed4cc8d6d44319a99865285ffc3ffefc99054b8303c2c1e175f053fb59a43b261f850b06bcda3f9331fff0f06b5263b93317ff0f7f87e5c2e1e0b9f0aefbff23e93317ff7b746d267b2321ff6ea4cc32951232b8990fc2a426415ee091f510c6e2662ffe8899510c877dc2bbec899e8f8830fb113317ff065485c3da3e21e8ec84cc3294154a17ff0ec985e143b0aad195d8ca8864195208e70bab85bdc2bee0a0f0a8785c3c191e1e770ffb87dddfa3214f6dd8cc2a942ffe09e50e8b878dc3bee1d1f0faf85b7c2bbe17df0eaf8313c3dde0c6f7e8cc59e51c521f2d1aeabb4663ecab5c8d68cc2004133a51910f0a8246c3a16096b6c8ca88643bca17e505ea85e4cb1d9d9198400826741202085d0aa6b44631233099d0eae82d754431d1198fff829b43d3a161b0f0d8582c121616eb0525823ac3d362e450eb8be86413e217ff0f0ab9604b1da1d630418829245855fa198b31963b374330a790abb768664cd61798cd0cc7cec157608db04ed85b1c2ef6bbc8d90cc295c3f6effc8c90cc2cb43a1a6b1ed10cc200413e20aa50bff8275510320a610b30855842a121d090eb387d9c142e15170b4b8765c3f2e0c57052bb7505fc5208970573859e5c2d21ee6c40cc27c4194a1d537774bc7a513d21f850601b3fa4148a16450fcf83184194a17b93d6c73fa610020ca504ce8754c3ffee9e90f518568c3b4615d30bdb85e7414ba236f2c76932442f361f9b042d8316c14b6160b04858742c2e16088b05058292c2b961f2b048d855ac16964fff0f4e8cabc146a0c350ab68545413020c310590929b410b21da5387c7a7a7a1921f3757349f11313d3fee948f47c7a63dee160f0547a3d2323d317ff0f7f876dc173e0a7f70647fba7acd2fa6968f88597dfc51eee98bffac3a52dd286e97b74c7bdc173ed1f10b2f65ba6180217ff0b20afb2410ad86e9cd7482d5c2c1e0a8f525466ba62ffe8ae90eefb47c4147d8ae98bffb8ba43dfe1db7053fa92a3c5d3b6c96b34b47c5f4d2d1c96294829dc199e16770bbf8797cf976453b37ff9c7dd0dc20baf0e97b13a67402f8c10abd82dec5ec208db0f6d857ec2b4e16870a938a7eb61d3080104f882a942ffe1d9343b4825442aa2175105b382d5c3fae1637045b87adc3b6e1fb7046b9000c2cf20b3770b482b5b0ed39b690f7b8583c151effc8cdb4c5ffde6d21eff05cf829fdbb91f3698552ab5a42d461657043b8317c3fbe157f0e7f87d3d2cd2167970b4824bb5ad3f56904cf87efdff91f5698552af9a582d2ca6906228585c106e0a9f042f87e3c2cf2896928c88227dc2d209cec4b4c586c2c160a0b058d9bffc6fcde1698f96a0ca4efb5c169be229a2ed0682161adf34c547c11beffc8cf34c55ec4016e740d734c586c2c160a0b058d93ffc6fcdd669e8f882dfb2cd3099d0ea987a8c2b4658ed0adf7e9a7a3e21dfedd34c7ffc145a1f2d21c885afb54d3d1f1057f729a6194a1fff0ef9bff2364d30821041c9ef842fb5e269865287ffd78d20a2d0656a372378d30ca505528567416a61fff0ec8854a43c1a17b945d485b943aca1f6506728bd8453761ebb04dd856ec177608db056d87b6c3bb608670e838201c3f4e0c615fc8874bc96be601905dfad7250b920cef0ebc95e7c3ce2dec90542827a43d260993062c87ccc3fba082b04598278c3a1671db0fc58a51317530aa525dbad704177e35d5055282a35a5520c615fc8980643a5e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa530eb1af113468b0c1b0b2daff643f36090b0f9582d4c2a9ac129040e82cdc2fc60c730eb187ccca34616f90ba2821cb0a8bc129059b9a9ecdf963ab16d227a516133a161b048d8582c3a160b1b0b2d8216c14a6c129059bbc4a4d76dfe458600857c4194a0aa50bc28761413ae1dd77b22c79c4e9460b310a9885504109215190a92825643bf21ee4ed22c26743aa61fff0b3587fac2c36179b0f4e8294c15660b6d04b185a342eba0c5505ea6f1163cc60b6cee22c216c2a36bfd8f622c55ec40167ab6e622c55ec16f608db0f6d8569c2a4ea444f222f3e150889a4459f0085434cd6584458a86a65e415adb84586118fcbbb08b08010440aa113d08bc5c968226a11744321716e422c5ffc2e1e1f7f7fe482cfba08b0c17057b8247c3d3eb0e90b8f6011614c208e70b0b8745c3d2e0b977fe487c5b9f0b1f5b0b6d8576c11b61edb0eed8789c174e1dc71f008ffd3f70b1fff539ca6084fc659b858af88329416a61fff5442825142a8a1d4505a285bdc3a3e159f062f878cd3b321df356c2bff243e3dad858fff854b43b260ca548c2ae615fd72d6850bc28761410de9a190b776e616194a6fff0ae782b0ca4ee0bb9418085cbc16f6255514356461613fa6433048185b1c3d8e08db056d82bec3a0e08c7045387ffdd90a169d0f76baa13ad0b0ca53bffbfae4193e17850ec2821bc2ddeda858f9887cb449b9ea8586528573c158663bb12a1821bc2cb22701056a859c42f0a0885539c8564c193e1f2d06167b216194a161b048d8546c2c161d0b0b858282c10b6084b37ff8573cdb220ac331dd85e95ab92086ed442c57c4194a0b530fffb2de4175a17ad0fd6821b4141e1f5f043f855fc2d121e890b19a94a43b261df362e4a641413fa64330481bc4142d8e1ec70ee38236c15b61ddb0f9d8311c118e08a70aed85435b20a0c014e82a9ce4157e15950aa082b543e5a4110ce82c3004194a17a50bc287615cf82156f0bf782afc3e6215950aa0829c43e5a0af0dc82dbffca4edd905a41b87ed3320b09d57882854351ff2b105055f7c417ddd2093ed882c56750c0a1f5b066d8576c11b60adb0eed855ec188e1e470ee387d642eb2b605730287f736c0b159d0ba1856f43f69e6058ace82f0c2dfa15f4c302c3004154a159d4402855ec3af60b7b046d82b6c3db6163b0b2385b1c14760a47049db0b0416ca16e55e60b50142b2a09950aa087f742daa0bc30afa750161802159d0fda821d4158617430b11820443fba0bf50ac085704d7761590c402c7d642eb2c5f96002b37e411b616c756fc700161802159d0aca826542a8272770b5082284b33e1fdcc7fcc2a34f8f629715dbca44a4127ec7790a86b5be593f2a3f90652855ec11b616475ea087e54dffe15f550a08308c17720aaed1fcc7d642eb2c5f956fc85b1c11b609876e60b37e35bf337450617737e618020a7b062387ed410ea0ac30ba1857043dd1c5f986009ddec3ad277890f638550415b608a1376f727e62b3a1f5b066d8576cd11208db056d8776c2af6098706238791c3b8e1f596e6087ed42e8616230fee833542be9d6f9840087ffc2c2a1d15058a82604184282f90bf7880ed3f92169d0f4e8e5bcb84a168d0b058256c2f361d0b52e48294b05f30c010552879c5def2f8f90fad9a22411b616e5059d87cec2af60c47047887d6410ea15c105587e3e618021541787c87d642eb215c134649998c10e9f0f9860082a943af6177b616082b6c13b616e5052382aec11e209c1043a7bde618020aa57e14a68642af6c2c1046d85b943eb66691047871de6194a17a537ffa850376f391110e8587c6cfc66ab79b7ff961eb96f3080104cea59e42bca1de505f285f9415be0bdf0a8087e759132dd798eb8832943ffe1df30a96a95e413fa643305eab4504df8e1d5ed2bce85e412bef6791f049e9cc3b9e99798552b23641586c4e94f34bf82410164c771f97855a4a3c1a17984f8bd9e4a32258ed72c0b75043ac61e1b0524820c412160a4afb3cc757c3e5a35d51b3c659e76eb2aa78f33cc569c174e08db0f6d855ec2db609c76f04669e6161aea79a1afbe16354f309d5763c729e6154a6fbb2c1582d9411ca16e51f008c53c174e1fa70f6d8776c2db60bbb2fdd7b1e75372f879663cc3294133a1d530fff85e0c1086aa690ef9ae165e2b2153efc3cc32943ffe81b95fdc827cc2be61df30ad282e9410ca0a65444cb47c485b63263045f9bffcb7b5bfb9d7dca2265a3e2e2e9045f6bee63b2697b905fbb64643feee1690abb65ee74432a3b91f008569c174e08db0f6d855ec2db609c73219b7825fc12777b0fac85d64676668c94eac68ee6194ab5b9282b85e94177208af0be7b13a413fa6433539c9bf1c2c7db5b9865282a94dffe77ff7f5c858fc2f0a1d850b37857bd1c521f2d768c6a6e6194a099d0ea987ffc16ba09d37d34877cd0372b0e90b9f606e62e6a96b8ff5cc282c2a161f0b0b058742c1116161b0bcd8256c19367e335fec65ae6194a1d7153aca236506721da50bd2a2ae5a3e20bb905d79d0ac3a5d8ab9e2e4a4ce51172bcb9515c9f8cd8971a2b9865282ee416eed8c10abb6f2e63ffe0b1b0f8d8582c3a16161b04658256c2d3a1e9d2e12ae2e591b21fcee25cc329571720bb96b9c6e2e63e5ae1692e358c32c4596de0919d9622e613fa64330b638271c11b61edb0f9d855ec15f615bb0a7d8bd84194a0bb96094b5ce42aeedb390561b9b63ae73a7390fe79d0ac195da73994b89f1ecdffeda5917c7961ebb673080104ce82aa43d521f770ffb8758dad91b339855285864489d9339865282ee42b5e742b049760ce6194a099d0ea9add6537b2e13905ae87a8c134615a37d349415c2f426fff05058582c189615eb0bcd88dbc3f2617850ec2827f43baa1f6f050f90a45fc7215bef09cc55dd0272d1f10e97604e63b26be38ff1cc943dffb1be398af883294154a505737ff8282c2a161f0b3bff8582c3a16088b0b0d85e6c12b60c9b3f19aff642f0a1d85681c990cc3e0609030b6387b1c138e15c70ee38236c15b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffee34ac7ffc121acb79718a6ea5613e21d530fff829142c8a0c17041b82bdc3dee151f04cf8217de9321d93764a85c7d5f321e0d724aba113d92b0ca50b9aad2543f0a91250fc76d257c92a1f8f1760be293c92b0ca50bdc8f194c3b27ad91b25826abb12bd1f10b3b662568c7a467d1258aff63912b159d05eeadb23e12b0a0d6232af923a12b1735484ac58354431e095ff12bf8e3412b08db32517025613e20ca504ce8754c3ffe0a0b0f058542c3e1668770b058242c3a16088b04d58586c2b36179b050d8256c1936581926398294c18a6175d214f9527c182667430bb178c563b26ebe5618ac233d47caa2190b276f456180215f1065282a957c2a1d6105b085d842f2ee5150b3cbf853ca2b81150652922cd122a77ff7f5c8325c2f0a1d850bf3b6a14102d89158652ae41413ce17a505dca9d943bce2dcb321960456194afe15d5f285b9b7c2b159d05a9a8f94148616430f218250c2b6ee61565f2b68543d7de615865282a942cf2d3e505a787e1588c9da158652baf94169ef015710aae415302a162f05dca40543d5de215865287ffc1416feb90b0585e941716161b0b4e87a743dda0c6d6ba487cec117608db056d8591c148e0bf5053a8784411c20850cc0ac3295720a162f05dcabf943d5df015855285b94d21e2f60c80ac3004421e1e270a938236c3db61f5b05bd8c22548621f58d7f2c2a95ae921f2d0f9d822ec4b7e08db056d8228c2bf616fb05b2823941572165912a17af96194aabe58fc2a8e9397cb7c7b0652ae4142f4afb84e9f2c2a942cf2e74905a768f96194a0aa55b7285e943f0a17850ec2b679419ae15d705eb859e58bca30955c829dffc3e5a1736e2f2c7ced343208db0b63990cbb3cb30456432a17242f1efee504feb9f043c9ed1e58f9887cb43ce235d5126e8ececd69dfee5a93b9bffceffe41730f278bd858d92d7491f009ad3b6dcbf2e50552a8e9419ae167953b2827f4c86616c7539c8236c2e6e1f3b0f968c25315cb4fff67647cb97a5caa3a5182274b974ecac86504fea8e9569ca489f1e409d64486be16c70ee38236c3bb61f3b0aedbc39369cb0ca57f5ca9ce4dffe158f0f279187c15860bb90ec787cb4184635d5045197e3d61c9f0e586568922b61cb2f610f139c43c2a4de0e5860085675454aa7650654826a42b520b5704fb877dc3c1ee7656bb2854352ec9d765e430825db2ecbec450eac79d97443217f6d3b2c30042b3aa96504f287f94182a0b170b1b824dc2bee0b1f046f8337dc6caa2190aaf78d962a1afeb97eb2a8e94149dfd6586529bffdf70a527705af82f3c1772ec45056187cbc3eb25fe11435827643c4e08db0f5d8569c5ec23e0119d5996eb52cb0c010af8ad9943ac20b610bb082e242f120b6704738745c3d2e804551d285b9c2a1afeb937ff949ddd88acdd0db32c57c5f8ca09510ac4876242eae1e37065ba8e9419aefeb96532aa99744321d36e532c3294dffe52770b6b82ee42a1aec45056187b5d708a2bcafe32e31943fae16f70e8f85a7d474acc65cdc28213b18cbd06504d6822dc141e1f5f6432a8e942a9dc46585058542c3e16160b0e858222c2c36179b7ad2721961332a884c432c26655549f0658b9aad2654431d065e0d2b4694d222080104cea5694f8eed3a57bd28240410ba1e77133583184a9b9f7a58652a8e95fd72fb8537ff8793c2a1a461f0ac79e9cc82e60bb905618bd843b1e286b0a9387b6c821dd3a586528235c2f72b1c0d1d2c32942f72c45973a48282c2a161f0b0b058742c1116161b7ad2c256c193658195fec6569610020ca504cea2694155216a90eab879dc17ee66bb060185ee42f3189a5e952a886590c2164ee8d2c7cdc181e175f64308253b834b09994952aaa943e6e0c0f3e228586c1236160b0e858282c1636096b042d82674dffe7e334352c30d4146a0c530529859f42a7a5310d552c200596f20a81695285cd54789d2a5d10c854db254b0a370bafaa213454b080104f887c0411020c810530859843cc21d090eb387d9c142e15170b4bb61142e6abb49057382665f14b09f106528754d084a0a450b2287914182e0af7048fa44951e4a09fd0f41990cc138ed9250f6d82ee4174e09cf05978f804e8558f25865282a9416a6f9250fd7a74947c02f32505dc8273c165e0ac31431be3042f8608232a80ac103e64b0ca50f329838413561dab0eb18582c3a160b1b042d9f8cc14a59d2586528569dccf208db0597855ec17721f590f32983842f5215ab0eb18886bf24bdfd94c948f803b24b60e106528799413561dab0b058742c1416096b7de064496194a17850ec287ebdb44a0aeeff12c30042be20aa5321985b1c138e1dc7046d87b6c3bb61f3b0abd8321c2b760ba70aed8bd847c02f644ed12c57c4154a150d2459b3f143e060903321985b1c3d8e09c70ae38771c11b60adb0f6d8276c3bb617bb050385c9c3c8e09670add82e9c180e15db17b08f805707184258400827c4194a9b850b308798412c28fc50bd287a942f0a1d85042882f9c3fce0b8b0b05824ac2a1a69a338258fcbcc866cfc5f622bf0a31f8b0ca50a86a6f15978a085105dc87b9c2bce0ac362748308c7e5e6432cde2c27f4f4e699790f7372f1617161f8b04258582c3a16170b0b2db7113478b080104f885ffc3ffe0a810b40825442aa21d5105a885d443c1209090feb822dc2d6e1eb70edb87edc17e20809653cb911413fa1f030481990cc2d8e1ec704e38571c3b8e08db056d87b6c13b61ddb061d87cec2f76157b057d8281c190e0c470f1385c9c10ce1e4704b3856ec29f60ba706038576c5ec23e017f22ba5142d3a1e9d42a2831b42a1acb457ba28582c11560c1b0b2daff643f36090b0ef5b03142a9a0aa50ea9820758252afd90639859cc2ae60b371d47b9b643c0a1d8d0f628775c2c2a1ee50f389f55cbe767c333a5170316154a1d5305a98318c15660833063987ccca3461ec504397dd163aa61feb0bcdaff6414a60c530f2d82acc2ce6090b05b68286c12c6f2c9040e72d1613aea3450b0587fac2f36) (ReplayFast.packedGroup 6 0x17ff0f7f827fc3b6e0bb70bcf8577c3bbe0a7f0b3f857fc155ab928cefac5ffda39208fed6fac27c4194a1d530bff87ffd35ea0b090622829142c8a0c170b0b85f5c106e0af70f7b8247c2a3e0a9f0f4f8267c173e1f9f042fbebd43b261529048682a956deae4950fc7859e5edea173568227dbd7f14a171edb7ac3294154ada750fc285c7c3f1e167948927ebd6194a1fff0a94bd26335eb09f10ea985ffdb1ea15ad0ed682a5c3e6e0c0f0b0785d7c2f7e0a7f0f3f832943ffe1529567a7b3d65d828248d67ac7ffdacd20c9d0b0d8246c2c161d0b050582c6c12d61fff3f198243556f1d8f5865285ffddd6a17a50fd2a3dd43dfe09ff0fcb8215c3b6e0bb70b8787c3c2f3e15df0eef859fc3efe08ff7f4aa58d31eeb0ca505528567416a6fd750eee82f742d460ba30bd187e8c10c609330a998295c3cae1fb7063b8323c2fbe14ff5b6487e14119e167944aa7f5d6194a0aa505a9a25d42e66169704cb822dc156e1e0f066f821fc18fe157f5294b69d43b261f85049f8553c2cf29b850406b815312eb0ca50552a56d5db6ace7505c18565c172e16b704db87b7c15fe1f850ea7859e5f5a9ce75ed3aad9d414ee9a74db3ac32943ffe1f854d3a82d9c2c6e17b70a9b824354969da758b9aabe6334ebb275050b85bdc3a3e0c5f7f4aa766364ebec750effa5ba51132c2350b7f830fc147e16775ae0a71d7706a0ccef63ac3294154a099d0fc2b61d43aba0c570b2b821dc3fbe1cff0fa7859e45d829678ec3ac2004154a80750640829843ace15170ecb82b9c2cf22ec16c2285cd5f1498075efda8543c2dbefe94efdac2a95776a080d5bda859e4189e1e777f4a6ded78f6a09e50e8b878dd254a0c4ee3dafc1942a1a0bf77f4a6eed6154a1fff71dabfa5411ce17570afb879dc2cf2cb79702aa8f43c76b0aa50fff827943a2e1e370627859e51daacb78f6dac32a43ece0b570efb8743c151efe9504c7656d61802159d0ec9a2265846ad1f104d4856a416ae09f70efb8743c161e0a8f68da6c6d75f3217f6e8dac2a943ffe09d573e0b2184121a09fd04bba08d42cf2dad4f75ac32943ffe15290400827c42ffef8b5054085a0412a2160905b382d5c3fae1637045b85adc3d6e1db70bdb87edd75321d931760b4a942e6aa4b504ccb32d4194a17b90630937dc13fafc64e65ac2a942b720ce50630937dc13fa64d769d2692d6154a08d70b3ca8f13f16b0aa504ce85ffd35aadb350eae82d7418ae1657043b82a3c18be1fdf0e7f87bfdf4d2236f0bcd8216c2c161d0b05058bb05ce6ad7350b3ca5cd3ae6bc8654b9ac9e2c3e9de735dd9ab21943e9e0ca50bdc906db766b15b9239b76cd610020aa504ce85ffc3ffec1350f40832a4155216a90bb38239c2eae16f70afb8283c121e150f0b87a22643b26c5350f3b859e5510a9535840687835ef2a0bf6e29ac2665e26af06505fb83185126ae0550adc9e3ec17318935933598bdbe26b080d055287ffc3c1a0bf75d0cb8153826b17ff77eaa5ba5846ac63505db87c3c2f3e15df0eef859fc3efe08ff4b1ac57fc155aa72975f8718d7d46a09f70efb8783c3a1ed2354fea7a8d754d2d1f1644ca76654a529235691ac543518699235ed4c822fbc46bc5294dc28333b846b1f677fa4608d7386a1df70e87a20642fed9c35d534b47c591328819045f630d7d06aaa6968e4bfd25a3e2c8996c4a828fd706ac86106676e0d6154a1fff0b3cb5a53d06b0c01055285674135215a90fb3877dc3a1e0b0f04c7a7f55aeca16790b41bb1142ab19fd5ed4c85fdbdfab0aa504ce8754c2ffe1fff0ec9bd75412ba0b830bc18210c2b2e0b9704db8743c2b3e1edf043f87dfd70b2153f51ea826642cf2090d4b3c68f56154a1d4f3d4aa69e53841bdd58bff8785c186e09f7058f8767d98ca179efaeac200413e217ff60ea8320414c216610f308759c3ece0a170a8b85a5c3b2e1f971760b61142e6abb4948eac2a9415ce16797c52707561002099d0bffaeb542bca1de50b6f8577c5d82f6d4c76ac7835cda9f6d58552bce550f2a0c0315ac79b57c0aa095ed36ac2c7c2abe86d58a86b8153f5ab2ec14dc26eb5709aa1ffeed6af31142ab19ad585528567416a617ff0eee82f742d460ba30bd187e8c10c609330a998295c3cae0c77064785f7c29fe09ff5b64a535549aad4d5853c854bb29abb2190f9f79357ff921f3ed26ac543589ab9f557c6a61356121afb84fc6ac3004194a1fff643082434119efeb95c82854bc17720ac30ed78a1ac3c4e1527046d87b6c3eb60b7b4a1867d5613facf5564308233b9eabf9550477832943ffe9b550486bfae5720a152f05dc82b0c3b5e0c23780a66d56194a1fff0486bfae54e726fff5c82876fc17721f2d6ba4876bc3e7608db0a8387d1d6672161f2c098216c18b61d0b0b858246c2ad6169d061a87bb43f2a0bccfcaac7ffc121aa7390edf854bc3cd21f2d436462556194a17a50fc285e143b0a08cf04778587d74aa09fd0fffb9f04121a1dbf5c8287cc41416160b0b0d85a743d3a1eed0636879c43e5aa9290fe66e956154a8255742ab71543eb60cdb05b28239411b60adb05038741c3ff2c4310542609562a320a712f6f8c223b8ab0aa5742a87d6c19b616db046d82b6c3db61f3b05038321c3a0e15bb17b09e4cc12ca152515989c6cbd0ab0c011182855043af60b310eb482b6c2c0e0804f02ac2004194afb950f408239c2eae15f70507bde543f0a1e771760aa213ef2bea790fff8243590ca1e77133583184deed879584feb2e53f72bb39504f28745c3c6e1fff6b4a9a443972b1fff0486b8393e72b297105ea6ce561802159d774a82054182a0b17049b8337c194a2ec164cabee15fd720b5f5c8282ee4179e1f2f056187cb41846f0151aea8228c3c4e26a1046d8287413227f72e4cac32942f4a17850ec2ae41414de09ef3e3db479416bd81958486a6e13fd2b2ec13bffae413bd2b1e91044c85ae3dd2b969504cb82add6d2af695e4308553b6d2b1fff6b4ac243590c996959760af453cd2bc095457269a57e12a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15650bb2ba7c4121a0a0b0b058586c3d3a0c6d0f968c32c45966e1b0f38b3e44602ab129361787cec157608db04ed8541c104ef8cd0f2cb51b43d0a1d7d04c17d9b6194a159d0fffb6c343b261df341c682435720a0a0b0b058586c2d3a1e9d0f76831b43e5a30cb0f3889375f8521f3b045d82aec11b60adb04ed87d1c168e08276a368260c16fa1d7d0616751b62b3a09950f9e8253348db1d537a06b12357f5a0b8305e98565c172e16b704db8743c2b3e14ff0b5fba8b4194a1fff41c6854a4121acc78dfd6c754de81ab9ad0b518574c18ae16570bdb821dc151e0c5f0e7f856fc194a0aa50fffbd035b61a1df346d688dbc2f36160b0ba58c1c54d1ac3ad0b3c9b5843e9dc3ad865287ffde81adb0d0ef99b5843ffe838d40ca87d3b1b5b0ca50552b6c35071a1f850ec285e143e9e0a1f4b5687dbb735b09f1065282a943aa6f40d6d86a0e35695a15ad0ed682a5c3d2e1f37065b8583c2d3e1fbf04bf832fdcd5a1f850ec285e14129e0bef04b7a5ab62cf2e094f356c3294154a1fff6d86877cd555a15b90b3cbb3d4129daaad865287ffc2a520ca504ce87ffdb61a1d930ef9832742c36091b43ca8582c3a160a0b04b58216c121a6fff43526d2b7015a0ca5055287ffdb61a838d48568285c3fae0c3704fb8767c14beb12d0fd287e14109e167940ca642b7be5a0a570fdb885655e9980ad8af882e243caedf2d860083294154a1fff6d868764c3be6b12d0fd287e15b4eacb2d0b208298416ce17970b7387c5c2cf2150d59ca72cb610020ca50fffb6c343b261df341c6ad4b5da5a1f010eb38765c2e2e2ec148ea7b4b7071aaf4d04a887add051a08d6da96c3004194a159d0fffbd035b61a1df304d4856a43b521f6705ab87d5c161e080f65a6ac6d3625b21590400827c42ffed18d5516829843ace1f67050b85a5c3b2e1f97052b858042fe2a68d0b8b832943ffedb0d0ec9877cd071a9a2d0486a4753345bda8d6d867a8b7071a9218d516c5ffd019ae22d0673827dc3c1eaf4d0f87788b62ffef40d4d668215c176e179f0b3f823fc137e17ff534682cfda85af98d0ba7750b7c85a15b94aa6790b6194a0aa50bffa0e352a9a0bb904d7878bc3e5a22cb1fe58e9e46196dfcd0fb2825942b8ac9c967c88264418e2a0950f9d77f361802159d41c6af735f79a0959048c878643fba154104ca85cf42fc2173159347ef3618020aa50acea0e3412d215691642ac7342a821fdd0eb285ce43daa167167c887a844c1e1f3adee6c30042be20aa50acea0e35d39a09690ab4ac7342a821fdd0eb282c942ce2157d180a82125bd2a1d311a9d7a7361802838d04acabb343c325be0d8e6c30042b3a838d04b4855a4590a15410fee87b543d2216710abe8892b5d9b0c010acea0e3412b21dd9048c878643df61fdd0aa087b6c132a17310bed82083359b0b536246bcb341666179757a67cb3790c2e2cd0b738213d5e99e2cd8600857c4154a167952668758416c2176105c4832943ffedb0d0ec9877cd071a090d7f5ca2453499baf4d0fff824357ba9f8cd860085675071ad0cd0fee8746413261e8505ac855c44a09d0cd8600a0e3416d21de3649482d63019b0b530bff824cc2a661e5704ffabd3618020ca50ace87ffde81adb0d0ef9ae534135215a90ed487d5c161e168f0407b2d35ff9217f6e5a6c2a943ffedb0d0a96a8d342cf28ec904bb68d36194adb0d0a86b35352a9a1d850bc2873dda3ca08f6e6a6c3294177217770ebb82b0c9765954d865287ffdb61a1df30486bfae57209b94d85528567416a6a78d6b2682e8c2f461fa30431b3935a9aa1fff6d86854b4194a1fff6d86877cd071a150d44aab13539c9b0ca50fffb6c343be6e4d4eb26c32943ffedb0d0ef9b8935749affc90e9f6e9363ffedb0d0a9685434194a1fff6d868764c3be6838d0486af453c49b0ca5055287ffdb61a1df34226be635589a167958c66b136194a1fff6d86877cd071a152d6d4c8593d90ca080d634a611362e6a0ca5055287ffdb61a1d930ef9a0e351f1a15b90b3cb01345d82152d0a86b0c53809b0ca56d8687e14194a1fff6d86877cc2a5aa695734a63e36194a1fff6d868764c3be6152d436a69e36194a0aa50fffb6c343b261df30adb831ddf31a0cd70b3c854b45d8286d5065287ffdb61a1df3553260e362b3a17ff04f285f742a2e16370afb8547c11be1edf04ef8777c3fbe083f10ac82a95a962d98cfcc6c7ffded92db0cecc6c32943ffedb0d0ec9877cc2a5ad095536a6c637ff92164ee8c6c200413e217ff7a06825442c120b6705ab87f5c2c6e08b70f5b876dc3f6e1e0105f882cdd051ac68d046b69a362e6ad48ce346f6c35451a92197f14b6a3618062ec1065287ffde81adb0d0ef985ee418c24c7d30e5a6253451b1fff0a96b6c33051b0aa50fffb6c342cf2152d065287ffdb61a1d930ef98bb0510c9d48d865287ffdb61a1df3484a71236194a0b530fff826b42e66169704cb822dc156e0a0f0f0782a7c3ebe0cdf043f831fc2afe1d7f0a9482a943ffedb0d4786859e5ed92154ec786c32943ffedb0d0ec9877cc2a5af6956432820342c1ae055049f76c36194a1fff4a0685ffde81a950d0f7f827fc10ae1db705db85c3c3e1e0b9f0bcf8577c3bbe0a7f0b3f87dfc11fe09bf0aff85ab442b294a8ca86c27550c1a165f05ff85dfc16fe1dff053b82bfc2dfe0c3f0f2f828fc2cee098f0aab87a3d821a21594e3a7043613320ca5055287ffde81a15290486b218418c217b90516858b43a5e0a794f6485cd59ee2e268c306c2a95e81a0c0b5606b162419520b570f7b827dc3bee160f0e8782c3c151e168f040785ab4ff66de494ea485a0dd8920976d606c32943ffe1e0f72947d0363ffe0a8d0f16a9033281b1f670a94bfd23481b0ca50bff87ffd5bea1ef30ef98219414ca16654b74a2265846af4997bfa82d5c13ee1df70f078743c161e1f0f054785a3c131e7fb36bb285a0d8151f7f58bffa77d5cfeaaa690fbf79fd65d828bf5644aaea65a3e2d6696c4abe9a591320a3f7164b88d317eb) (ReplayFast.packedGroup 3 0x17e5048b8745c146e1e370efb8247c3a3e175f0faf82b7c2dbe15df05ef85f7c2a021f9d5b768313c2cf22ec10a94b75e36ddb0ca56d8687e1418062ec1065287ffdb61a1df305ea859ac12d6156b0b058742c2e16174b0b2d8246c18b630715fec70bb613e20ca50ea985ffdb61aff6d058483114148a1645060b8585c2fae0a9f0f4f82e7c3f3ec8ed0fc2832943ffedb0d0ef9854a5c929c8ed855287e3c2cf20ca50fff854a4194a1fff6d86877cd7529ff6d865285ffc3ffef40d6d86877cd48da1eff04ff87e5c10ae1db705db87c3c2f3e0a7f0b3f87dfc11fe09bf589685e943f4a1f850ec285e15908a174f060f85dbc3e620ca50552856743ffedb0d0ec9877cd071a09d57b368339415ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x150f0b878223c191ee7ed0fd287e143b0a17856d3a879dc29ee1f7705fb859e5b449e7eded86a8fb43cee0c031760acfb5d7da66bb6d0c7afb6194a1fff7a06b6c343be64360d9f6c329418ca30711bf585e6347db0ca5055287ffdb61a1d930ef9a0e342cf221594a9aa21931bdb0801065282a94133a17ff0fffb6c35071ac2ed0af28779417ca) (ReplayFast.packedGroup 1 0xfffb6c342a5a0801065282a94133a17ff0fffb6c343b261df341c6a37b43d020ca9055485aa42ece08e70eab85d5c15ee16f706078283c121e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b92 : f 92 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 73, 136, 153, 184, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 73 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 184 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h73, h136, h153, h184, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b92 b103 b107
