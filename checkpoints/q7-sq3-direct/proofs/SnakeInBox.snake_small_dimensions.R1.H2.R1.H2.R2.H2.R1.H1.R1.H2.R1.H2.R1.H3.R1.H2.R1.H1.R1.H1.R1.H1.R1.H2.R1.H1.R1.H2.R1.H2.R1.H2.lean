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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 84022336846697872777953286) (leaf 84023517546404981246148614))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 88520954929301) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 31338833174537) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130304812884133)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 131404458746027) (leaf 129968307114532419996565670))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416622097)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987412517) (leaf 33538661720085)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996881045) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))))) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 93696104730989123407855654)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926681115943860034904130)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821735768226848834)))) (.fork (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (leaf 128107668906183)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688525))) (.fork (leaf 59928820162629) (.fork (leaf 59928820162573) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130306960662733))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 52232104534031) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 139639713815582235803861190))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178579145) (leaf 132505178546321)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 1744981))) (.fork (leaf 64327135158341) (.fork (leaf 48933972254741) (leaf 64327135043605)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 134704470319301))) (.fork (leaf 134704470319253) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 103367511432038939215151174))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 135804250415303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804250415255) (leaf 122609976631447)) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15772442819) (leaf 15772442787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 110016824881924623630630956)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074417) (leaf 141303419347177)))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393817)))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8255332459)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 16846315755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276517) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4292907)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4489617) (.fork (leaf 4424085) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (leaf 14698266670) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38119047188) (.fork (leaf 38387613732) (leaf 38521847846))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39058980934)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 5210681) (.fork (leaf 5292669) (leaf 5374599)))) (.fork (.fork (leaf 44162933309) (.fork (leaf 5456529) (leaf 44834103871))) (.fork (leaf 5472915) (.fork (leaf 45505274433) (leaf 45639508545))))) (.fork (.fork (.fork (leaf 46310679107) (leaf 46444913219)) (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 47787254343)))) (.fork (.fork (leaf 47921488455) (.fork (leaf 48592659017) (leaf 5931723))) (.fork (leaf 5939787) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff899f6509d28a4213f01c9e0e87075fd07487ff133eca130512b03f4039a81cd60ea6075381db80f6407c107dd83f1c1f5e87cc6898014591ffc0fff6696a1978a12cc1a50fa50a670567942590b10509d9de951012892144951c6c072a0737d0f6a88dd121874303d380f6943daa2305114438e039d80ec40770a1610c16075503e1e863c39980ea00f7e03f350b0a67d939f8a13a510528859431d1d1c07ba5f4f0f6ea67d939f8a13a0eab03ec2fa787cd533ec9cfc509d022a4dc1a67d939f8a13a0bda073381d440ed80f5f03f281f597d3c3e5a080288f7428b228b91ffeccfb2696a19789cfc5096684e9431d103c0431048701cc40e680738072f21cb1126c50db27b6a13780bd4446220d28e5b825e055880a2c8fff667d934b518bc065e273f142590b100b1a02c514274a1948a9a05673be0a73f142749b74396e145cccfb273f14274a1748e4e03a201d800f600f6a03d621ea52bcb36fa99f64e7e284e942c10e34071c0733039b80e5cbe9e1caf509d2856a1da680ad4274a15050a647df84802786542742401426ea1481200a13d4cfb273f142741f6e0faa5f4f07c9a7afa3ff89b021f7a1ffc074e27550ea787ff133ee849c3ff899f65089449d838e81cee0ebe03b403b5c1db68edf03b333f1076343ff899f6507c439503a380ec40f4e03de03df80f828f8703dd33f107b743ff899f6506e427e0393c1d0e0ebf07ad03d780f628f6707abb39f87d3c1ea20a2c8a2e47ff03ffd99f64d2d462f019789cfc504a03f401fa41cd40e6b075303a9c0edc07b207dd81f781f8e07e407d7b3f4d13ec04f8027d10df50ef88f4643cd21f3174ac8b2605338293e7d9d33ec9b02503f45ed0399c0ea2076c07af81f940faccfc41f2d4cfb281aa30581cde0eab03b801ed00fcc07d867e20f9aa67d940ad0e62074e03b483d6c1f6e0fbf07d533f103e4d40500a2c8a2e667d934b5a0308e4e074301d100ec007b007b501eb19fa689f60775a13789cfc4dbe0f535011473703aa824013d7e11ee890e039c010050a2c8a2e47ffb34b518bc065e27e9a28ec0a3c09f6027c013e896664ffa440f010c41c6c0734071f2396d09bc05688faf0400428b228b91ffecd2d462f019789cfc4fe427f4a20380e340e66038f2396992fe84de967b4cfb273f13d7d08a807509b830401428b22da91ffeccfb2696a1978127e04a00250812880e380e76039e03b681d9ccf4d94e1120007ff133ec9b984fc3421881c680e380e4e0398039981cd48e6e03972395d9cfcfa7a1ffc4f6527de238ec0ec0076a27af876e87ff133ec9f300e6b075381ec80fbc0faf67d887cc8da104c0e7d343ff899f64e7e27d2a12f09b8007d2453382c983684141905678a9687ff01df11ffc0b2627cf937003e9414591ffecd2d432f0299c88b485649de9063966c093e4d190c07349ebf4f7d425e028b999f64e7e27c413d7d0e8807ac43d4a57966dbc23dd145cce7e048701cb19ecc051647ffb34b50cbc3d261cb708f74517339f89eda84de27b9a24380e58cd3526e00e5ba67d939f89ebe874403d6336dc3d4d33ec9cfc0eef471f03bac1cf63e9e0ef315619a6b063947ff019000c82073803f4a10050a2c8b6a47ffb33ec9a5a865e2786224fc094004a1025101cf01db40771076733d349d261d961d8e8b26056b0299c4cd24f4442f50261d3554b1720a2ccd2d43acad52d13ec04da278983ad90a2c8a2e47ffb34b50cbc05f6132493cc10a440506075d2d885b1fc23dd0a2c8a2e47ffb34b50cbc166646dfa1b810dc48dc646bf01b001b0c06c406cf01c400ddc0e0f071701be03c36852a59118972c09108eba42890d88475dc28b90a4c108946cf235f81b7e16661d6d4cfb275513c050fb2cf06677b8f9b828b23ffd9a5a865e27498fa7828b23ffd99f64d2d432f13bcd1f5ccef8274987d187cba2c9815ac0a67273f4834a774014591ffeccfb2696a31780cbc4e7e1d9e83e797d3c3e3e0a2c8a2e667d934b59cfc0a9a276bafa7815ac4ed903bca27d89db432349a6b4e7e9d7b0a2e673f4c0385172a9dc0a2ccd2d675e212f013ec051647ffb33ec9a5a865e273f01f219d888564222d213680b1138be0a2c8fff6696a31780cbc4e7e2545a1622721414591ffeccfb2696a31780cbc4e7e0777a1f2188d885642545a162055281b7e090d915d565647a1e080288f74517333ec115c08af03a901d580e98ce92073da13780e92851647ffb33ec9a5a865e273f02c980bd41cc46231106966ccc28b90e928b262741a2b5865060478673f0365d1b348d7e0361037fc0e200708408d051647ffb34b50cbc3e531d2d040145b523ff899f60a56052d814b814bc0a5f02e101ca41cac0746074781d840f4c0f4f07bd03dec1efe07c003e121f100f8a0f764900028b968200f6f4593133ec7908851647ffb34b518bc065e272b8e1e647043ffd9a5a858a272222b58151e941e0379237991bce8d7e036001b081bde070815f2818210aac85a055c74d2d60bc07b9828b228b999f604da271781f211f3c8ad6271c214a24e3d32cc8e361ff219570703d20588dff46bf0365cbd7d375c1cae0f8f6711050780ad032b2199808c114d9426c1038425100bd7c28b99a5a8c5e1998050789c2285260844a36790da48d7e0362038381c4e078242fb015a170c423dd0a2c8a2e431ca3ffd9a5a865e1a7c2d1946a4e13a4090d8365d0d988d9a46bf01b000d840e2f06d381c540e104df1181ca1e096cb4079544670972c0a0c1ec00f8306448be9a33190ccc8cc7066701a440d720568028b23ffd9a5a8c5e032f137740f18ae9203c1214850bec05025c310a2e45ff0182117d4134b42911c8c8517337481cb44dbe44dd8f06856b06454649832b22696a317965fc3ff899f60454071b039d81d0c0746074d81d401d4c8eaa26df8e97854d4d999f4f0748a6de23d3a2cd536e51eb7166a15ad16929b6e87b48b354da4453382b58164c45a505172d16d0de48de7437a235f80d840d86035f01c201b364da54294b34491f4322182b4814591ffeccfb2696a197824004d8826c9936641ead16360a2c8fff6696a31780cbc0ace8005051647ffb34b50cbc3879028b23ffd99f64d2d432f03d5a2cfc14591ffecd2d432f01620834a0f56612308f7428b218e51ffeccfb02ca82cbc0b32059a064381cc00e640e9b074f01da00ed40f5a03de03dec0fb80fba03f001f8418f60fab449b028b99ab884de077b335050f94cd2d462f02c9814ce0ad69a95051647ffb34b518bc065e03e522c989a780ef666a72159015ac42b660cc07d0a696a31789a828a6726a3235f81bfe102c856b4d2d462f037b81bec070a599f051647ffb34b50cbc3e530fa10fff6696a317888d885ea215a82b383e8414591ffeccfb2696a31780cbc0a9a056b463d87ff133ec9a3e07e9073583a9c0edc07b203e101f780fc80faf43f522c9df0c414591ffecd051f03828b999f6346903ed23f5c1f9e07b607c703abc0f9c873a0593134250a5005290807ac7400ad27e0a322a0a2e5687015a50f0533ec0ec0076a076d01dc41dcc8ece595583b1d164d32ba1ffe8adb265621620162e4ceb2677333c99964d1a61ffc0edb03d883f1e673c3dac1f9c077299cf051647ffa1c70126cd3ea1ffc4cda452b01ca81d1c076207a701ef01efc07c147c381f1964663dba145c8ffe266701fa41cd60ea703b701ec80f8407de03f20f8c43f5414591ffeccb22664a24da0a7c14591ffe89361f35115f87c9a3e0622bf8f9306cf441a61a1f0d4411f1c2d0f265a85ec993b4b2ea21379350a1118f9183ea49e29bbe41d800ed40eda03b8c1b382f4099a5a53c14591ffc0fff6614219700cbc051a051d028f8147e05201f35101a493b040dc2646a39d80e78076003b101da40ed4076c076d01db90ee007710773299a48af885e97c470ffe2628932257c943f1e98ca4c6b62bf1053c687c3e4d1f03115fc7c98406a197c83e3842e227b50932b27691ade8cc71a882b43c0800cc6c456b05f4c6548845245dd0130946508cea81e21f521ffc07e9075381ec80f8407de989b0ffe02b2131680fd007e9075303a9c0f6407c103e101f7a627d15f8829e343e1f03115fc7c98406a20d303e3a624c3ff86cf41f921ffc4c4903f52d1511ffc0b1f0f99343e1f26885c42d4a4c4103bf24d4198081f3a145c87ce49a82b438145c97d31972a2ee8205885e502f081e2509848dff4380acab80bec094606bf01b0848048dbf06ed81b780a129fae11ec8516431c23ff81ffecbba4240013f013f409fb027f01c981c9e0742074381d781d7e07a503d303d680f5c0f5e03d8a3d981ece4bbd462f024d898048564056701ea90f50cc040775227da2c2c28b909bd08fe145c8fff65e2116141dd484de25fd22cde5e2c14590b688fff45b3a8cd50d4a86a6426c81994199c0eff43c5233fc1a2c0d6b03d430e042016c263199581b650db48db646dba403c21120d7e036001b081b0c06e50374837781b364bc865e881e490c2c04e844e7a22f9eacc23dd145c850604a7814a9144e051102442138977d431a90c2c44f30f2544450f550516451732ccc13ec07aa47752137a205c14591ffe893681b908f6431c23ff89706859502cb02cb81cbe0731074d01d381d9e076907ad83ddc1ef40fb607db83eed1f7c0fbf028b23ffd126c0fff5f26a16c518bc06a443532331c199c0cc603540341c1ad64b8f42b212e150ad00f9f612e113503e4d2e241f3ec25c03e4a762889a92e16145ccb85426f108fc3e4c1de93a2ed9560a2c8ffe2537228ec0a3c4b6e03f4839ac1d4e076e03d901f080fbc0fc703f212ccc0fa4be1a428b23ff813ed25620a2c8a2e45b5218e596b885c002e081838183c06100320019040e7007561b29227d81df684de906505164517218e5968a8c87039801cc81d360e9e03b503dec0fb80fba03f00f81996660c5e04fb01f411dec84de21b3a15923ff529e095144b3c45ed0399c0ea20f5f07bfc1cb82b2474fa59992ce41d5d2cca0a2c89f62599238d80e8c4a4d0e950a9a84b908f7428b228b90c72889a258ca27f813fe0500039401d101e9e07b020d3227d809f404f80775a3c991e7687a9426f017a874d09ddc861f0516451732bdc1fac3e6a2034927601f9e07c607c703abc95f484bc04f78da010f48b51042b48b43895fc32f90be98cf380fa8ad09595711c6e3a2c4d41655c471b23a2ab6083bf327690ac9271a0a2c8a2e42da23ffd13ec04fa027c12b8d0b740736073783aac0f8807e6077d21378851a8564056711d3c7d341001145c8fff6569210200862071a0394839980e3c84de256a21590159c474f1cb54385454d4445851722da9957c8b7e039a01d481dee87a243cca13781f2e85ea02b4878011c1c870846bf01b080d7c0db624910a2e6555a1590956c84de03bb1119890ec1de295628a56039503a38888e1dda88cc056821bc01ee40ef08e9684950a2e47ffb2a8095308e3a073b81d840eb084de215632a2d9c1c28b91ffe8a56039503a380eec84de24b5c2ac851724a0c951641c503cb3265891c0077847c7a3a580bd4440c110c4247854d47fe8200a1459145c8b6a449f812800ec0076c076d03b9994e089f603aca13781d8e8ad602f510e504c3428b918bc06621a1f21d801db40ec742f44a6fa0e287659334b519828b23ffd126c0400447b23ff81ffeca4542048102808a808fb071b039d81d0c0746074d83a7c0ea00ea643aa03aa8829e8c5e25282159067a0874842c812919b2f5112194948ad60e910a2e473d2137a1d4c1d21948c471b23fc4482a4bc8a2e8517216d10c708ffe24389283d0b740b76063b81cd81cde0eab03b801ed00f8807e003f301fa17c989e4b435a235ad198e0cce066312880944cca28426f4a27a23605f4c77d5288488d80efa428b2136962dc26bd5d7428b90ac84a15077d28e581ffe8ace07d323e698cc88bba88b90a2e426f03ffd159c0fa6611f8f9a820023ff893e08816049d838dc1c740e77075f01d840ed00ed6076b83b6d80d28c5e24fb111980ec8c9fa16cdc7f985172293c1d8c85906cbb0564051723ffd159c07646001c7fe87ff126847cd449d824f483a9c0edcf87a93be873c03b001d880ed4076c076d03b99655649dd935d41a61f0349dc82b449d79a88215a64ebcf81486ce1dfa0e38d3ea0a2cc9c11f250d9e869f4343e2035115fc1f1c49c603bf3272893441f52145cb510568742228294c1d185172137888d89350611fb5108200a28b916d4893f025001c700e78076203b603b681dccb2ab24d7326c109bc05e921ca09878517299862be428b90eca8ec742f41268c0eb2c57c44d7826ec09b836605a2d40d8145d04da81e50ffe062f1264917b40e6703a881db01ebe0f7f03ee1072c7e3c1005103e073423b58e5b8200223d91ffc49754204010c408640866038d01c701c9c07290398039981cd4c97c21c2a2a6869800a2e438f2137a222c28b91caec9784527b8a487ffa16406cbe762e1ffc4966452b01ca81d1c076207a701ef01efc496a0f830ace92d349681edd47fe0f71059013c53e3787ff125141cd60ea703b701ec80f8407de03f21256d1534ecf61ffc07d264a801df11ffc07cc42c805f084f1431d70567935496939243c1ffc07cc428b213682fa6213a45dd0164014f69ac2910a4891244e92438927e87c091c14915249b01f401eac0778569383e3d8cc88bba56f50568047ba18e58fae89fe028081ca00e880eeb569381005145cc66443d4a2ee888b685901e8781bc91bcca30206bf01b000d7c06e0248b018290a5207804874811e92362266e0bec1e021deead27233223e5d177405906d0705648a250b6a431ca12f091d88b7e05ed817b817bc0642039a01d4818f407d1647fa2b587cbc10051f2e85ea0607a38391c1e870846bf01b000d8406be037c837bc1bfc0db606f3921053f40b2c6098d08f764701239891bc890e23930e5b82b2015a00fa00f56072d83a5a15643d3c91a81ee60c72c8d721b3b234d0ac80c87239307d0847ba12141d2c85688ffd08f7431cb0d9d0ac848a04483818f81eacc8c942f507a983d4a22689184098e436e21b101bd5116e9158445b45b521bc91bcc8dea5e8e835f80d8006c4035f037fc1b1e0dae06f7837f80db80b86495b919141736095748b30401451722da90b7805fc222da16407a1e42c15181020ec858418268e4c0f8f42f52b628200a2da9127e04a003b001da81db407656448322490bd43b1e8724261e90963ffe08028b6a449f81280094204a2071d81cf00ec0076a076d44b38517226bc149e04de04dd839f81d6c07810390121dc1e0cbe495ee72d46136741e1a43ac2b58777c1e0915ac454543c04574851722da90c728ffe02e001704182c0c7f0320019041cdc073803ab03b7c1f0e07e503f4ad94918bc4852077daf42490ae8a9a2426226ec3c443ffd1f4ebeb142b28f951f24c28b909bc047424268e2f07d3c2a680ad1212a159d119a145cc8402421214a421128d9e46bf0383999e4ad807cdccad4200c2ee890660efb428b316b409b40f9b62b1919900fb28a67059305066262c17a87cdc145913ec04fa027c03bed1e6e8f4747cda28b90bd4481b2403320610d7c8d7f4292029381afc06c003740375c13b4b3cf13d7096f02380cb048d2c28b9900c86be46bfa1b051afc06c003610365c0dd00ddb06eb81b40211225a6429101448227e97d608029248441321b6908ca04aa036001ba44edd1fc91c740e7703b081da084443b1a2058b1d006ffa7fc81afc0d978ccd47d7452b01ca81d1c07bc07b731c6c655c445c48162c7401bfe9ff206bf0365c8fc047df42a297af82a317af87b731f703808152220588dff46bf01bc80b202a3e08028b6a63b5a296c0a5c0a5e072b03a3c1ef6081b05bd015681ede851663e211ea58f7085ea04fb0eee851721984201e871046bf01bc81bdc06fe02a422a3d180e0b263f41051663d4a2ee80bd40eee633283dd9164c04da0547b158c0de497d306bf042ca3d44af9d35743dd9164c479b4388235f80de40a8e45dd01e054c5605f6078ba2ffa3bbc403c8f1a88ce15f422ee80f02a62b078ba28b90c7285f60283079fc489678d6145c863943ca2c86517742b7b177881e796cee878153158130508e40c5a02fb03c5d0960064442888142435768d7e682d08f7438821c451c4e8d7e036001b101bdc06fa03690c88c5baa158611ee8516431cb1c9913ec04fa027c11d218eac8b2f02cc016680e640e9e03cc21e850f9485ea21742e9a167c118ce080288f763a7a21a810d6086e2392072ca3a521d010e82874942f5452aa11f91b703cac38f81cf60ef689ad0401447ba28b90c72902c58e8037fd0e0087014ff9035f80d8006c206cb836981bb60dee06d581c488e5006444507877290a242ac7024422099118e047011dd08f752d70a2ea31ea2b6e38c42da90bd4448c22e991c70170c8be7029a45d182fe2c5d86c3b09310d88f4028cee07ca07ffb14e515ee4681439601d240acc25c9238522ee84d8242970f0505b4633ca17980bc4257646ffa1c010e0287024703235f80d8006c206c301b101b4c06d906df81ba01c1c070a038a01be80e3006d0036f01c481b9e0d8708448403c5bb646db46b7a1ae5198e0cce035a01aa80c688c6a430a0185816ee8795431310fd079f51b4d198e06b406352b4b40c2c0f3e62030795834e01aa0254c46cb430b01e55842041e80f050fff4635235a91ad68665066701a781aee0d26035311aa88d74864502ce0786d17be42108d1508f6428b218e11ffe863c464f88fe917de0bfe03c6228784be29fa445af07789122c15ca0a2c8638431ca3ffd0c444689634b018f1193e0624032881948482a0644479f216c50a42c406059b0140a323416d10c728fff43228167047d286444fbe0786d0b900b572105074683cac28b90b68863945bba99ed0c4c06450f0f8f3e8396014591ffe8eef56938159809b417d36073448c1f2c0782a32f22ee80bd4102c46ffa1c051c0c8d7e036101b101b2e06d006c39198c8cca0ef6073d8caba25b4b49c8cc0145a0a2c8e3e5693813682fa6b7d611eec65b4487c647847ba18e58c8e859802cc816681d3c0c7e222da164014f606f246bf01be41bf40e172319816150b0c84720c5d1c048b570620193d040145b5214d014d40b8644132257c0972131211ee86396315a2cbc0b32059a063d83ead0f948a678c65053e85d742b74816237fd0f088d7e02fb037b82ab517408bcc45ec0777a1d240f90878242fb0ac4510fc043e129a91835177405e602f1095d93f548dff4380a95d00c040d7e0361095881b7e0714036801b780e25182a8b50448c136092b796ed81e0911ec88f7428b228b90bec2b114f0da9d2410fc05a012e5814240f1884c9024421e55193c96664248097680c2209460240a31a9140c06b452f90b75db20d17a88b521de60bd41c04211ea9abc3a64100511ee886a0435821b81c7c8e5e43962299c0bd445d145f382fa816d4c48c0fbe02e190a7c0561437cacde837d49608557c100511ee84bc22da22ee88b7e886a0437039790e58902c4533837fd1afc0dee0557a17d83904145909b445ad22b185f4c6072902c5315916901e0ec3871e3705164e02116ac0e5804da22d6916a981cc3ffd0acd144a89190c428ac65f4e14cf169a0db2974d678d44606263102ca231240b11bfe8d7e037944b8a2c6a12f08a7cc58762c729abd20588dff4380a38191afc06c203620365c0da00d87059317bb8ed48f8f87ffb16193b109d9742f50e5603b523e7a855914fa0a2c84da09b3a8d50468c983f0d23343e1d5f0b6a42e0b6528200a2da9127e04a00250812880ee312ce66102daa1ffe8ace02b301e102508851644fb1158c2fa6078243c4115901e0eadf545dd039f95b0439f9b2c423d90a2c85b4431c23ffd198c86644333219a55a4e0cc70332833380cd40691035201ac80d680d47035c8355c467226760635218d116eeb1ec18f083118473a30be8a82453f60d331448775cf8198a243bda84388c5e228903bec89e440020ef105164517314990e684533426f4527828b314a10e58c4d442f5013e809f00e474392b12308728e98a0a2cc5111c7d0b6a431cb13c917b605ee05ef01d4818f4451c22884516828b228b909bc450c477ba27da23a514481dee8f9742f51f8e828b227da22d42b6c55f4450c22850f9785172137a27a4100589ea1e0047072383d0e108d7e036001b0869e006be037c837bc1bfc0db6077ba7e81234a8a6a0413210a523b417a869e03bde0b20da8e080288f7428b228b989aa89f6027d013e089b088ae0457839ed0e808741426f1137011dc852903a4a17a8678c448c71630d975fb2235f81bfe95da2508446c21110eefa268c4cb8517213780bd512ca145cc45a073da1378896485ea0e9344c9622d1284a259311b088b5130e896a37fe14f60b1b151f0eef58e8040b13fe432ae06ffa38191afc06c406cb8361e25b4299c164c5dca0b205ebe1afc0b1b2ee7354b0eb3040145b53128514ac0a5b029701d841e9e0f7a07bd9129880041ee60ad00f6f42a421bc98720379e11eec49c44870243c56f41cb2080288f7624121150115c08af0242812181cee0e8e03a7111681cf687496241a2b5a242c37fd0e028d7e0361038380e24100f460925c902c804789fc40e96a23da3a181d7c0f4e07ad9116886ce3bae88d68595074d81da00f78446c222d0ef68663219990cd28cc70667019a80d4806b4889f04bc85fd2b7a03e483db888be84bc88990a9a20012786455bd02ea15ac1c0458b91c0424eb0748076311168777c70100b20cd3a0a2c84da20e98d3c1198c86664334a331c199c066a035201ae41aae233984290400615621024875240020e95074507bbc2fe847b218e187ae89fa04fd813f88816437f028b228b90c72c40d03c931068201e442c426c83bfd0f1485f60b4f2ccac17f405fe0f4d3304828b216d11ffc05214f92a1a491a4c86160332833381a2c06ae06b58273d18ce8c6a45c7017445dfc14590e20c26306bf01e290db204d904c7214853e4a8946034921858ea8d084d7a4a403e0a2c84fa027c01e4987e83cea080288f74517295d91bfe87014703235f80d8406c406cb81b641bb606d003890361c2112100f874108f74517215a04b9243c042f3017884aec8dff438021c050e048e0646bf01b000d840d860362036980dd0070a037d01c600da0071206e78361c2112100f84370400447b2145986ce843204330219c877e8a3b028c013e809f00450472321c910ce08cc70343015a0483027450f21095d88728e9a20a2c856821d990ec008a084d9071fa1c850bec3e6645ff079092bb42ee84d8242971c7f0670433923399198e0cce0334035be1cb43ff808a80e86074d81d401d4c8eaa21c6217a83a4411c8480284650463820990910896f02890261913ac14aa1ad60d4e842906d94ba6abea836ca36d91afc06c2038801c221c5d0dc61c4c403c0ad097820ad042970e7d05f605ff1e428200223d9101e08ff86fd0ffe03d8a17a83d45000872d43ff81db607de07e38ecf43e9410c41c740e4f039501cc41cce43591cb706be4360a361d1afc06c20362038380e240e060807948d847ba14591ffec2fe475f03d381ebe07b404839069918bc065e21ac03d59834b000a0ad04346435f2361d1afc06c4036c81bc81c0c257603d4a2da924fc853405c322da9098c8bb7209507a942f501005145cc3162199229a8866686f2437a237a91afc0d860362037fc1b3606dc1e8ab0b0c4c74164054b41005104cc329436ca1b711afc06c406ff837aa18841005131c84c6442b10c851afc0dff1a2c87808517236581b2e06d603790b1704614046904afa23b90a52ad227a3a43131137904a836ca35f81bfe059064310401428b213e809f00f26479da78106d3886d9436d235f80d800dd60374904d112de047013d508f7428b218e51ffec2ac4597816600b34076803de01f700fc004841f03231780cbc42b20d9310ba83e5417f055fd0ad915ad0b6e0a2c8b6a427d013e00f3087a15d34278100db48b86436002f9c0a6897ce08028a2e45b521640669c86f246f321bd11bd48d7e0360036180d8806be06ff837bc1b3606dc04c721319253c8b9b2160af455107605297a2d040145b521bc91bd48d7e036201af81bfe06dc19848826859342b59fe787d0856b04c8914ceb3520b100fff458b81f29364c3c301f570400428b216d11ffec28d452b814b014b407be05b7101a90cbc0f6e42f504468853626af0f754299212587b887ff045447ffc28b983c285f61f330f95868b2866116992790909527df284da85882141907811ffe85ea213f301a5162e41d00ecd0fff5f2523e59162e41d00fad051647ffb09c518bc065e058d02c5c6d0ec26f21390ea1c83a03e7a7cb61f62687c17540f9d0ad6192634af828b23ffd845e4264432e019786a2085ea02b4b4dca12d3e30838821c491afc06c2036c81b040e02d15e0a2c8a3b838b0c5e2127a3b581d8c923f212581d9155bc1e19203289abc3b35072c84948a9a7f9f1d85654b0ad6847d424107c7a17a95b1c145909f404f803cb23cfd6396cb02843c8ad602f5070104d822b5c4807ac72c0e20871246bf01b080dac06d9038082639098c92b75699051647ffaf9311f34865e2040a17a8199c06a605b3b08841f4c8ad6195741d187ffa2cdc4d5e1f6283ba42020f05343e0f13421002390900948028a0f046387c34ee54d2c0635415a04608ab5b46290639520aa2ffc16ae420a432c25b6847ba28b94bc2a43c028a82898091084e24b8305f620f0a100511eea57646ffa1c051c0c8d7e036101b101b2c0d97036c836fc0da006de06c38422483d03cff158d210f810fc082642349e9285172253c55d8850604c32132509a8772a0ad0cc166a208fff458bb6868807a1c410e248d7e036101b640d82070112bb0d1643c141ad1307eaeba0b20d99a0bd417c2090d8efb9358adefa145ca37707cb2ad8d2058be4b4f15047407ff1056d0b1041b2449d81c701cec0ebf03b001d880ed2076a076d01db90ee0077120d2899a5aa743ff883484197427e039381d0c0ebe07a703d6c0f6487b420d28d0f83db506647ffc3ff81ffe8431071b038e81c9e072a0398839ad1cde365b462f01629e7f43ff8831a0ea6075383eec0fbc07e420c70f8d43f54317a098c14591ffec167462f027d809f404f802c502c5c814c417320bfa16541ef505b682f0416d439803a6c0ed00f5a03f03e49839481d180ec207a603e23e49822a01c681cee0e8703a703aadf24ce7a91ccc0750076b83d781f6f04ca7c9a4069206e0d9486cf43e4c1a1f01f181f1c0eaf07e30f919f184100111ec8ffe20a6210240814047e047f039d81d4c875420a70d0f8757431783b53000a0a2c8a2e47ff104d90b2a073103a701da41eb60f7a07db83eed1f7e3e4d44fb013e809f0077a4797a1e8109bc406b0f930fff456741278413212a913bc1f99d9ec3ff80fd00e6a073583a9c1db6076e03d881ec80f82f47a08028516451722da981ac3e6a20349037081c684f9207830429127e04a00250812880e38073c03b001d880ed40eda03b801dc46a96aabb04dd813706cc0c82269f436521b3d0d4417c98343e15690aaec0f8c0f8e075783f180f6c40f103ed22c9881ec078942b486455a76428b909b807905b30333f9b3033ce8be9b3ce87ff01fa41d4e076e03d901f080fbc07e403f521f310f348594195eb45487ff103801d4ef8c2145cc0db1a1f03abdf1843ff9f36c1d800ed40eda7c530594026f34a7828b228b91ffc0c5e04fb013e809f040b9449d838dc1c740e7703af03af80ec20768076b83b6d1dbc0edf03ac21d711d8c923f0f0c8ab7809bc3a7520328766851723ff880f64096205310009182c0e6f075581dc00f6807c403f001f980fd08efa47cd21f61812e3cda145c8ffe052b01ca81d1c076207a701ef01efc07c147c383db90eec8f2743dd2137a002c100111ec85b447ffa2cdc16ce86a5435321994199c0674034d01a7881024002452b814b014b4040502a8280302b8c16d10c708c170306016d80b704b42145c8ffe027e0393c1d0e0ebf03d303d681ebc07b147b383ba90f248f3a43d4213780bd4e82e687c1f1a1ffc093b076dad0f83b9410010b688ffe040b024ec093c093e071b838e81cee0ebe03b081da01dae0edb476f81010080c0b6f02dc81459145c8fff459b82d9d0d4886a543532353d198e06650667019a80cf20d6f033e01a681abe0cda035701a50806889f6027d013e00eb084de0763248fdcfdc14590c70c004023a100280c78c023451b83b190b2040274218267a0260500645b94123f192634dca00c100640eb08ffe076322efc247e2d2d063521859cfdc12f0fcbc23d90a2c863847ff1002c0a42a16903290120518ce843a0247217c6003476a02184309818d48bba15bd0ec6856f8aa782f53a758517226ec3ad410050a2c8a2e45b523ff87faa893f025001c701c760e76039e01d800ed4076e4763afabc55a431e3155d8f8093ba4b92703aca1a910d4a84de02f50331c0cca0679067d834bc0d343eeb07672ff7113eefa960a2c898745930b68d119c0eba427d39a287ff0ff3c1cd40e6b075303a9de8fc10050a2c8a2e47ffafe55103e0431071b01cd00e70072c5f57876dc55a431e3155d8f8093ba4b92719a0238f90d4886a54667013780bd40cc70332819d81a7406a0033c833ec1a5e069a06bb8fc2d14760518051b027dc09f404f81d3c8391d0e4abf641f86015b01cbc8b260467011e108d4057e5f6b0776d152ee9fa145c8b6a431cafaed097804de1f608fe210b8006400320839b80eacecf60802851647ffafd790822071a03a901d2555a431e3155d8f8093ba4b92702f501a910d4a8cc70332819e419f60d2f034d0fc2d14760518051b027dc09f404f803a021d057ec813c845930fc303a64365d1b368d7e06c3037fc1b6ee2c616d486395faba2df80c840c8607333b3d8200a145916d48fff5f972296c0a5c072907a783dec1edeaad218f18aaec7c049dd25c93817a80d4886a54663819940cf20cfb069781a687dd20f765f7a2145909f407944593015250de486f446bf036181b3c0d9b08449ee6828b2fc250e6007ca4d930ab4863c62abb1f0127749724e06a44352a331c0cca0679067d834bc0d343f0b451d81460146c09f7027d013e00f3087a15e8e878107e1a0fab4593132487ffa2cddd30c3ffd7d9afbd27dc28e4e03d4aab4863c62abb1f0127749724e05ea035221a95198e0665033c833ec1a5e069a1f7581eb17de63ea573450516427d013e01e4c8f3b45930f4743c084c920a2c8fff459b8fb8c72888a3b028c028d9d30c145913eef4a27dbe0e57767b0400447b217a87dae3e494219021980868fa5a63f8fb2e08008fff42d30744566bc3200421101141111c236a166e3d2872890400447b21459767a843204330114109b20e3f5f330721874301d181d3607500755077cc3a44faa17d5cbeb11f4e0fabd08a80e8603a303a6c0ea0fa9e1cdc0eaa1d4d3e02873d83bdc1dec0efb077583bb9f53cd454777cfa7015eefa92677ab7a60a2cbe49473d227d86d0a0e97458d815a5848c100111ec851642190219869821c7a145c85b447ffa13780bd43e751f3701cb9166e0b67435221a950d4c8cc70332833380d3806a8034d01a781abe0d6b09530e83416ee851642da211411476369e5902a1744184c319e1ffe8ce643340353816ce8b371357872e9f2d0e3f875f81ec5687c3dae08028ffe040f0d96c735c402d665606d946db242241afc06c206e381c401bbc07083bab0f0f458f0f82d54349af068b286d94ba6b30f9f278fff87ffaf8090b141da975350b371ca33ad69a1f07e29a1f0fd682c80f969a1f0fce828b23ffd0cbcf80a0a2c8fff5f20a16200b20e17a145cbe3942948291c0a4c0a4f0ee505d443e7428b95a1cf8da2f84e2aa6cfa1f3a1ffc07e9073581f09f0ccca25a2a428b91ffc3e2243b001da81db4076e43b883b996556075942f4813780b22d29e1ffc3e1603f4839ac0f6407c203ef01f900fd485911a2a2ca245174f8242400343e1b290f8141f9e0f8e03db0f8280f9cb2ea2ea9121b4aed05900f9d051647ffad1b07e34d0f87e3428b9687c04de0efd0401428b228b916d48fff462f0f3f87a46bde0449f812801c76073c03b001da8126c0ace1c3c83b1d0eb284de02f5014590b2009874d152f3b55b46926042390231c1d768eba427c36948200a23dd145cbdd3420881214090c075203ab0e1e40e928e7b426f1df385172f72d09bc3d261c3c83bd81dd60eee767b0401428b22da97aea89f6027d013e07b628a5b0297039581e9e0f7b07b7a3bb90f3c85900239017a80a9286f2437a235f81b0c0d9e06cd97b4847baf6a5121c090f039a01ce00e589df31c7d0401447ba18e57b1e859802cc83ee80fc207ca477b26c980f3087a142c8011c83c083a684a1b81b6508f08d7e023281af81bf4082642a005868200a23dd0c72bb3d44ff814000f600f6a03d4a3bad1e768f2642c8017a808e41e041d34250dc0db2847846bf011940d7c0dd60413225bc4f5411d024003d581c3c8f5ad1e9e0f7b07b7a3bb97152f20e7ac6873207dd01f840f948ef64d930f56c7d5cf5690e5007b007b501ea50f588eeb42f501641df7c77ddd9ec2e38253423d90a2c85b447ffa2cdc159c3879155d876dc3c32369e45b3a1a910d4a8d4f4663819940cd406790697834d80d380d6f06bd019f00d1c069a034f0357c0d2812a61c3b0b594679c8b7742e88eb9018ce8a9706130185867881a1d4da2a10e80a0a048150b4852187ffa2b399b74e1e471f41c49212ac72e1ffc0e6b075381db80f6407c278eb06f246f5235f80d8806be06ff81b71b4e4164023d4379d1bd486c2036201c200db8478a1b2e8d9b46bf036181bfe06f471550638433d233d9199c066a1a9329b31698886ba3c150e0620590b1e684d0fff42c402c68162e0ace05b5218e579e08b7e05bf81908190c073403a93b3d828b23ffd126cf39a08028b6a449f812800e780ece5e4b87598200a145916d48ffe1e48a24fc094004a10251038ec0e78076003b501db91d9c8ec75e4b81d6513ec056903f8a1ff81ff605165e3a2136863b217d342170217c198c866443332333d14f60cc70332833380cd006700673833dc0d220695034c81a901abc0ceb033f034381a340d2e0358019e80d0a06b90344814f06db209bf07efa3ae908c20fde43fe023380fd88ff603f921fe41fcc8fe75e4e23fbdda241fd81fd607f407eda25e87ed428b909bc05ea04c3ab68d08c8498208028b6a47ff0f1e914b6052e072b03a3c1e9e0f7b03e123dbd79043dda1ddc85ea360305690547a1bc90de88d7e06c3036781b36d4961ffc3c73073583a9c0f6407de767b3b2a0a2d0a2e5e27a1378137607201e3501d240f5207ca767b3c5c1e338f191e0741d58279094296ef908f7428b218e5750e8500028083da877103bae11ee863942cc016680fc2377c42b485c410e008c060360029ec0df42afe080288f7431caf069165e059802cc816680e640e9e03f08121018fc07ca47d5af0c10bc2102c46ffa1c011c0c8d7e036001b101bec0dfb03860361c27d2082642a01fa9851725c407850893a056b8ee1c6688ac6027510a2e45b5215a44e049aa309c4a884c1bcc85290360018290c128df7139590479df0212f0782a87495e0797a79e072f03c0e5807a90dbf03e6d54b417a9e0641eb01cbcea1e080288f745b52efd5115e045803ab04f211b2e86cc46cda35f80d800d8606fd037fc2f228db7037a04ea114d60a8709d084c6847baefc5121c07384d5f3b3d47b5015a4145cbbe8429488860443e975225a9144309d421bc90de88d7e06c301af81b36cd12080288f7428b2ee88772a886e048701ce00e588e3e472f227d80a2cb1d91c07213682fa68cc64332219990ad20a7b0baa2331c0cca0cce02f2840b10ce00cf7034881a540d3206a406af033ac0cfc0d0e068d01ac00cf40685035c837fd0e00870143812db641afc06c00361036181c8e8d97037401be80e240dcf04670574063cc84e26d630401447ba22b8115e048503ab01d252f4e847846cba35f81bfe102c4d5f06395dc921905d9ecee400f52ecf611ee8516431caecf50a0005010775a1eb113ecee021b2e8d9b46bf036181bfe06f408163211828b2c764701c84da0be9a10b810be0569053d833190cc886664667a1fc5198e06650667019a00ffc06700673833dc0d220695034c81a901abc0ceb033f034381a340d2e0358019e80d0a0698035c81a246db2053c054b826fc1e4c846107efa3f79119c07ec43f923f991fce8fea5da1815300fe08ffa07fb81fe80ff00fee04c787ee86f5a1bd91afc06c2037901c058ec428b916d4863947ff03ffd08e83a8745ed817b817bc07e45d6d076a475d28588058b83e5d1f5c95c3765309f6701d0401428b228b91ffe97c20d75024d86cf889f6026d0c2a0701c97d342b4829ec198c8664433322a3d198e06650667014d80ce00cf7034881a540d3206a406af033ac0cfc0d0e068d01ac00cf40685035c820996db2047103cca233808f08d974366236691afc06c00361036780df20da7038404224157e8561430421694110c0a4e02d92114110de76821f2e85900be10e1e46f883bde0b6886385b4f2e1d80ba205d202e80761918ceb9b03c130fff42c503e5d159ceaae080088f642da218e11ffe8b371c692b49c699835181a6d2e39469ae0c6a53662e53143020d6a46670331c0cca0cfa035301ac40d7806ac067f81a780b62b50c45a7819200a9c05f00240ae9e40ae08b77553f011780af8081744a73953828b228b91ffeb9271d4d03bdd09bc09361d4ea2cdc72888a3b028c028d9d3b43eb9164c14197531051644fb395a828b212f00bd439a2427d013e00f3287a244670b68c098c924844b781af91afc0e0e16da0c0f828b2e2f11476051e028c028d813ec04fa027c3a788200215f915fc920c042338359cd485b49cf502bddd274e9d07ffc2c9997342b3855762ad20ee921a910d4a8cc70332819e419f60d2f034d3a618200a1319131cba6244b7812a88014cb605b54100111ec8fff59e72e804152e33c4040ba6d150874104166bd0b6a47ff03ebd164c08ce090d869cc5b46cb621ffc3a4003f481f310ef8879a47a3211c80b201ac513c505ee863ae38a256150a2e5d1aa3e6d1df68f474239017a80b2004de0d6285ee92cf43ffd73da39ef5d0601e5574588ace155d8ab49d144e2a40f90a78a0dbf2dac820023ffd166e0b67435221a95198e0665033c833ec1a5e069c033a01a680d3c12a619e72e804152e33c4040ba6d150874335e5c5907789184c15ca0c28d4220bd4e7ee3c0838b1436ca36d91afc06c2035f01c400e1031cb245308f647ffacf39675a843a09a2335e82c806b144f141e7b42632dab9211286d0436101b04461823060f230eef42c837c285172293c09bce2a21ffe8588058b828b91ffc39da43f4a3e6d1df68f47479ba1f65358a04de02f506ba89244e6d5739c39d553c505f09be643ff81f5e877c43cd26b144f141aea6d390401451723ff8149e0a4602928e6d81f5e879a47a3269cc2f841aea1a7c2233808e40d9758c0035f80a928dd60efe214d86306209a6880ddf2145c8ffe03e623bbd09bcda1e0a2c8fff59a6216a0145e0aba444db363831282ddd0c708c4718f6018f10be0d06e0a2c85b447ffa24d83b6e1e191580a7749199c06a44352a34e80d4006ae0663819940ad80679067d834bc0d340d771cbaa2a5d54f605a605bbae61563d8c8060a2c85b4431c23ffd18ce8c6a4623817100b8c063c5a0da2cec146e0a2f0553acd78ec3416d10c708fff5cb40319d18d48c470312818f116ee8b3b02f80171854fc23d90b68863847ff03ffd63d8063442e282efd63e685d2032302bed46ba410671881156718d0b260a0c8486c4374ad154431051647ff08ce412d404c045d5a13605fb416d11ffe8d3b035201ad071d416c6718838e5467308f642da218e11ffc0fff5c938e4a43b6e1e190ee92da790d4886a54663819940cf20d7a034d0357c7258b1ec02e28309871fc2dde18ce8c470312b920828b2e46c7ffc35bd0d748cc7033501a9019ec11563ba50516431c23ffd0c78b910424d0147022ac8679433d2331c199c06a4035a035d80d54e3d2080085b44edb8786456029dd25b4f22ddd199c06a542e20171819d40d3e033282b9d0d340d775b91063c42e801748169c1050432aa15b80be2216909f60aa787ffa2cdc71e0ad2916bf05b4431c2319d18d485d10623b2ec8633a31a90ba20afa16b28b77847b214590c708fff435421aa9198e0cce035201ad00d7205b145a782d380902863c4282030986ca8319e11ec8fff5a8c02cdc69b4a6cc4667033e80d4c06bc02d8a9b5c820c8e284672d3ae0cf48cf64667019a80d5426cc5a9321ae98f643ff815ee38111c5721fa570f20efb47cda16400bd46e8e660e100216d491a5596b098e85172e27d149e38a27151102c26ad05905a690ffe1c3c81df11dde859013c53720851723ff809bcac320a2c85b445b523ffd70c685901c3626b142f84278a18eb879ed126c0ace0edb8786470fc8b371b4f22d9d0d4886a54663819940d38069e09530b59416ee8b9f05c322e7814f615261ffc135607d7a6ba868b23c3a0a2c8fff449b351d82da23ffd166e369e56b282ddd0ba205d00633a3099c12c14591ffc0fff53c5024d8159c31ee1a7805d443be414591ffc0fff43e62e175126cd4561dde851642da23ffd126c0ace18f7076dc55761e191c0eab4d1166e369e45b3a2ee80d4886a54663819941a5e069c06b781a680d3c0d5f09530b59416ee8b9f02e88174018ce86110613018580f2ab82519e72e0d03c14cf1040bc1001145c894f02830cf08131c8817436ca1080368a8d7e0fea8ced11b7433290993051647ff014643f48aad702f887789152e8d76358a278a12bb046953cf68782554305518129e07c8479f2da503cac3ffd0b100b17700b0516426d014591ffe893605670c2a061e689c664a90401447ba28b916d48ffe0d6285f08113437bc13c50df300fd207cc47d7a1df134e613a84d750d1643bf88a7b02de015250a6c08264238812e4098c84c54527829180a4a13a41a7c2365d0d988d9a46bf01b000d8406c60372837581bf40dae0374821696306095f422502af809c408ce02442161913b48aea55930a2e5be3a13781df6377c1ddf37c347cda3bed0bd44d5a6d0e8a2e5b3ea291c6cd65d52374484665b89051647ffa12f06d900936051723ffd6ef689af05278d100159c0ffe1bbf8c2a06f0089c61879a217c085c17d34663219910ccc8cc70332833380ce00cf7068d81a440d2a06990352035781a1c0d47035801a140d3006b90787223d90a2c8a2e431c23ff8136c098f078f2de0508f8050e02230148509a289a74282a2598f2245dc480f43ff9b88c28b9137607824816139787ff0dc7c688032871bba03ebd6cfa1f220a2c8ffe0d750d3e12748346506cba1b311afc06c006dd01b941bf406e0037481bc41bee1da91bac01f3109b430a81b88a28b91ffc08ce18e1a1418787410050a2c8a2e48078136861501751181ca5f4d198c86644333219a5198e06650667019a80ce00cf7034101a440d2a069903520357819d6067e0687034680d60067a034281ae41aae36d9119c81e55119c372102952da9c63be84c903c622518098087824258812b04f6e0f3e4413229bc08e40542621527b6145d102c56c10a2e47ffa14a4148e05260ee502b380a2c8ffe1b7c83ebd09b430a81b6d01e6964a897d34663219910ccc8cc70332833380ce00cf7034881a540d3206a406af033ac0cfc0d0e068d01ac00cf40685035cb6d99b7b8db243e4414596d9204da18540c0e52fa68cc6433221999198e06650667019c019ee0691034a81a640d480d5e0675819f81a1c0d1a0358019e80d0a06b91b6c81e55119cc2360a2c863847ffa2718692e9bff4287011180a428a0704c7818f1134eaf9002d5017e5b12cd9ac95d4100516d4863947ff03078183e07e947cda1f6535d40a7b02b482a3d0a6c0826423882c391bf48dfb46bf01b001b2e0d9f25ad0a2e4507830ec4ed495d86d50098e426321e4508e4da226d368c32145c852213ad230ece46411e908f288c70232811c5953c3ffd166eb58a63aeac2a0d7c97ba46bf011c411be0d97089f847a87ffa2c5c0c2c0b3711b28786418ce8b67435221a95198e06656cf317ba460d0eef4dbf2a9687ffa2c5da78c15a43c00b45d0e11051644fb013e43ce4d970baa43bdd0bd4688a687c3f3e1ade0d776a0f040145b52296c0a5c0a5f03cf2164008e40b0e46fd235f80de42a3e145c902c58e8077290a4cd102688036634816324c8be10d10020584ece63dc5f4e15ac32ae0e07ad1008164d0f839d43ffd0accc9e6164c121b08161a378be9abec87ffa1671b28cd0f87ebc10010b688fff434a834ec0d480d761583216c50c948afa02b8215c9083405c802a7053284e7aac646354100516d48ffe07ffa24fc094204a2071d81cf01db4076e43b883aed6a9685881aa722c5c1d9c847204f5237591bae8d7e03600365c1b3ed4960800a6ba424aa109446dcd6dc6bcc8bba119ca18c40d5086a943552331c0cca0cce0348835d81a1c0d1a06bd819e80d0a06b91adc223d90a2c863847ffad7e40c788645050388d51142e0a1a190a212051afc0b3e11ea2383817be060a53248eb6847b214590c728fff464f8286c0a428eb6428102818090285aa032aa2fbc4bf40609590d2383917d67a420a2c85b4431c2d6e5184e06151aeb21a09198e06a806b782ddd0c7884b4050d8d6f50b8ca0056b9885b446b7a1ae5198e0cce0348819980d54d5820a2c85b4431c218f1143635c0466381a440a42b5bd425a099f85bbc16d10d1806a86abf09c70273013c547ce13026b12319a5fa63ade11ec85164517218e11ffe863003120189818be358d031e21914140e358e4667019e819f40d26035e01485665a0a17050d03add6afeb2144240a14981afc0489059f08f511b2e0dbf06ed02f7c142c84ce44378123908b211ea6af216d20d728cce033305f4dac141ad10d6c8cc70334033180d0817d344510d07035508ce5114414590b68864505038d5c9199c0d07068b81aa816ee84a41903213c0260423d90a2c8fff433d034980d7805215996828681d6e8481590a22cf847a88d7e05ef836fc13363ada684ed56e16ee84b4026021390278c10010a2c863842602105809c804e6040ba148508440a1b027929d1031e43b996556328a694f35491a45b543828b23ffd0cb8065e07732d468763c1459145cb5244527014a46556900f44fb01c411afc06e81a978d4a44d52a6ce4308813b01d7486161a938ece828b213601d6c8eb75324a18012fd4d49c68de3b3a163c42520d54d33a2112d09a0a2c8fff42ad03b1d6a3689f61354a2b3863dcd3c21dcc85e802ca34a787ffa2cdc184cd36a0a2c8fff5a87219781d8e0ffe1a7687cc87ffa2b39a7e423d91ffe8b3b11ea244382980570828b216d10c708fff58f0818980c480b77431e22cec140ec81e1ffc34f60f990ffe1a5f8e6a858f04e91a1343b1c1cae074815690d3c1a76c2cdda72c145909b417d359cd343e0f9d0b26646f1e19135fa77490c6886a448a1b1ec87ffa2d9d0d4886a64663833380d500d6b119cad6282c808921170c18e16998063c47ffa311c169c05b1435221a99198e0cce0354035ac467218d21ade86b94663833380d6806aa1a6228ce52bdc16d10d542d174d9909f61a5f05169a1f0739826d011410ce0867246732331c199c06680354035bc1ad626cc46a708ce463a818d20802a34911a70cf18152c854a4263229a9135c317869180401428b22da91ffe89361a1f21048127e04a1071d8206816f60ec75a35b48a847b25f4d10be0664433321994199c0d47033d01a600d725f7e68d285691d8f0a2e475b2d1f90bec33d7590d2383d0a0c050903600cd2d1c2c18860c728a7b0bc20cb550a7286f04378a35f80d80071007078386c0c88860a43260c6f87ffa159865f4d11e126cd0fa0b1c34680900343e871d81cf06514d17e1bb68dde46bf01b081b3c0d9a684d0a2e5330b43083610379c9ab4299c159eb4ce145c89ba68ab0a2e44dba755895b04c685172d11868888a470293042254f681dca036921b101c4e236e47ff34419a12b3c785172293c1ffc2b0b5a200ca443e6437fd2744440208028a2e45b521988681e8a5b029703d3c1ef607c003e28d040683485691edf34221a14238691c3e8d7e0362036780d9cd09a2128ac2209682dde35e423de0a2c8a3e051fb37685172291c0a4c108953da01b4938d4ac223a5c3ffe682e0f6f42ca32d582f40f6f836b036fc1bb60e0e04af09d7c304426ec3c0c18e5680a8642064301cd0681085e81f2f340642ca0f9799500f97999ea17a067be8595039801cc81d360e9e03b403d680f7807dc03f001f840b2833e319f08145967d207d058f70cfb909b4cfb267d497d3077b215a59d24cf399f14100516d48ad611810ca854592caf20ad2b33a0ad2adba59bc28ba25761b6616d4863959dba18380c82073803ab015a59eac28b9137679ce0b280c6f470d235f81b3ccb0a159c1d2a11bc44fe1ffe8ace19190b4c1557612651979045295bcad28836ca5d49577410010828ced6080085b4431c23ff80828cef263dc8886082a082e0553a2b9d171e468e163e33966713082e0aa1086f021c868750840101804c724af44cd41a910d4a8d4e4663819940cd00679033e033999b1c2da9660622c919c5a26391c368e1e4b7c01b001b0c0dae037a0cb29173c2a5a145c878044dd815a426ac86f2437a235f81b0c0dff070f22a39971a5d49151c28b967048a4f04dd81c801cfcac2e159c1d9266fa8569116888dd044461c825b348e7e42b4b25586bf01b001c1c07113c110516428d028e824ca96a513da81ae9252ccc2a1ffe858c15690888466ac0fff459b8163016ceaad2155dadd4847b21141368a088e19579a1d8200223d91136043a021c81205343a8422092b051647ffa32e81976051a051d028fc4f6aa8ce26aa90015a1b2ad31fff0639470721c211afc06c2038801c38ed0c100508f48479423332a6835cb306828b21365369c3e6d99d418290bec1e22665ea78c4380a1b080e2407ca03d481d240e5827fc553b8a2e85172a9dd9964509028b4164597bc36793d6c1b42201686d946db235f80d840d9e06e3837fc0e200dde03840cc702112cc4a11ee8a2e431ca14880a1005090244219110bfc0897554d0a2e431caaa8829541b651b6c8d7e0361037fc9694c10c2004b5105c344e7524cc105445fc4995580c95e98fa473b0f5441b651b6c8db746bf01b081b0c0dff0384038791cac5f4d0ccca36355f50a2e43d481d240e5807ca4f570fff459b84acc08720b6752283210831e2a9f45bbc3ff8287c077e42f507ea890dadac828b228f9952410050db206f2111ca2639098c8a9642a523819107c042c2457098e42632255957c418e5151c86f246f3a1bd11afc06c206c301c400e100e1e44c3040142a522a5944de960e0a880a6a0413210a42b0c42259424688027b48860463e1e0446430594653f05fc030522f9c170c8dff46bf01bc80a948a96453f129f85172293c6082422654fc1206145c85290ff91089851723ff80edc86621dcd08df4d650471104d0ad646930516428d028e964ac8c08304c15a59414100511ee8a2e4294892150e2087124713a35f80d8406c406cb81b040da4ca3a16d48bc605e70b86823ca11e9118e0465238105e81d8f05291242a1c410e24a3301c4f0594449309bb1cfd0a2e45b5218e517b605ee03a903f3d0cc4325b0c0d0400447b214591ffeb04d119c8c925199c0cde0339019e80d2006a60228a114946da088f02228223810ee881753a7a281812340cc70b52a16c90d0405a814008510870721c211afc06c206cf04224fbfc9d2d111c3ffd0b140b170c56210e408741d5f119cb23a8517214a43f04403e0800866606838c90509848c27030a8251ceba416d11a0e0d6b02612130518cc84a448c31a185369a55396efc9af024361419437509bb1e0f05e822350400447b235bd0d7286ba4663833380cd406700333033d808a292b302292bec4240c168410fc156616d4ad334e8101bc90c128d7e02fe23478f40860a95f3ad3385b522a590a9485342609063946e381c413b042b5c9d44100111ec8fff4eed812050b6488870ac586a493698efe82f8064a830a89cf82da23ff80aa492b40aa105c50c690fff45b321a91198e7e5a0c708fff433823399198e066806b783538ee8cad1d111c16d10d502adf034e015b082843ffd159cab4a0b6886384623818940c78861216ef0639432227df0bbac33b955b833be0b68a5cd0c710a2e431ca13b913ae8c3b0fcc84e298e205168816054a85b522f1c179e2e1a0c708fff45b3a476c5b3417940c0a0602060381784fd54403d0e20871246bf01b080db20701461904da615131800d750100511ee8a2e431ca486c2748047a49e8842501b2e86cc46cd235f80d8006c20372837581bf40da70374837dc1bbc318242920c64863300644465701958632a858542388237c08e4082642442138813ae89da420e02ba954bc18e5192c0c9715ed0639465701958587c100516d486394535814d8170c882642388c60c09c409da461d82bac0c888cae0b0d0c5b48c1317c13b1b15f8d750486c08f4a161623d30914200a28b915ac121b0d7504e9008f49419084a040b01b2e86cc46cd215251afc06c00361014d80dca0dfa06d381ba41bee071506ef020990a548471625b0401447ba28b916d4863947ff01f9061d0921b0d7504e9008f49419084a0365d0d988d9a46bf01b000d8406e506fd0369c0dd20df7038a837780a54b117188f0c4b508e208df023902099091084e2113c8275d13b48549420e0256c18762a9745c32191115d40bae065b0585847ba18e5621a0644461d8907009dc8b0f4497812210b44134342b50aa5d4eaec2a608028b6a453f81500170c8826430f13f985b5218e514ce31081887819114ebc9369621b0c3b02d00af6831ca32d80cb02c3e0d4806b462010401447ba11c411be082642442168410f6aa5e0c72b0f84308830ec18cc86444311032d8587c3ffd48380af64587a2cd8e84c10013158843a021c8655c102e99990eaf869f858b6aade59c50a2e45b52486c35d413a4023d25064212812a346cba1b311b348d9b4da1235f80d8006c206c3012f01bd606f906fd0369c1b5c06e9038a81b281bbc070502952c29061848a670547a29fc17ae861e05cb84ee8200a23dd16d4863942a6029ec151e8a6b029b02e19104c85d605d7011c40ac297750587224b80c888aeb02ba01221559684ee554ba1331564cc2952fa6989155a518913b0d0401447ba2da9114e88a64497012210878087a0413211c408540a8f453582e19095c0bae027722bac5874486c35d41419081612a385172291c126e049c0844a77281b3c8d9f436821b491afc06c0036101b101b2e06e8037901c101c1c0dfb038c037381c4e047845b5218e51ffc0471023909ac909c4227904eba276912b604aa061d8c18117b605ee03f2216f8181c860842b485ec85b5218e5170c8644431603ff860aa305712f087cc853f82d5c2c2c2da91ffc058102c104aa4196e87cc42eb0549820021aa10d548d574663833380cd40670033d019a408a2a36d3a4f0d9e436821b491afc06c20362038380e027f860a2c8a2e47b781d241f3607ca178903e3d6012852902930c0a80f9cafaf428d2fd2828b23ffd0cbc04740844a36790da286d246bf036180d880ace06df836f81c4e2a7945dd0b7d43158886f021c810e80f049d5f178ba1340601c2ade59c90fff42c40162833ce89c633330a2e47ffabf39142e052417e90bebc0f9c8ace17f829b4d4dbe8670433922c5c0b140cc70667062b10d500d07021c810e846722ddf33330a2e47ffa1e310a220f3e57f222ee854f2ad3d42c402c5c21281f221ffeadf50c56210e408742fdb5400aaded0b14bf0608008fff4cab8205d12ce04c1524921628cccc263d7c8414591ffe8cba065dafc4828b228b91ffeaf9f03e7219885f5e8cba065d81468147427b50ed4aa338200223d90a2c86824683a9e04198e0cce10b8a33180cf2067205030120508a484514443810e440bc10013b522a7a15690aaec5b942ade0229211450f04843916f80205d54f2842405dd04c1828b23ffd18bc065e17c928ce50d508cc7033802b3825660452421c9d5f96fa8be203e4423d90a2c850c0817212c40a428a060f341a6c85172bcbd0a040a4e03c1228b90a0c0508028481e5511ec88f747ffa11d05e9c048842480bda80f18889717b78976809028ace021d18ac82c40237c47fe8d7e06cb92d5828b218e54ed2850c079f223784dbe858802d60bd640c8887114edf21b0008cc0dab12b60498862d090454bc28d7e038c21c651bb606c0036101b980dd8506e0a2c863946cf2367d0da086d246bf01b000d8406c406ed838380dc80dd706e70389c0c888bfb179d0ba5c3c643ffd09a02f3442c401628159c6ffe5b941e1b44cb0b4c1110c135a145caf2746cf21b491afc06c406ed8389cf13cbc7d201e87104389235f80d840d970360aef08517214a91bb68dde46bf01b080d7c0d9a5de1078c426485c3513348946331b0a2e454d015a05dd6865c0292014a40cc4100f43e721c410e2287124713a35f80d8006c203620365c1c1c0dab036081b485df21e0a118e275e080288f742fb0bbcd17741d0a5ddf2df5177807c891e4a42a858f17af9250a21f8087c2ebd09110401447ba1459145c8b6a47ffab7cd18bc065e173b0ba210a04052603c1217d80a0c050802848912c0f2aaebb438821c450e248e264713a35f80d8006c206c301b101b7e0e0e06d581b041b7c06d21111a182109108bfe0fbe21324172e04ce421f020994ad8966611ee8638431ca3ff81ffe86444f0da327c17f60e0e46bf036780dca0dd6037c838bc09108b5a065baba500f18ae98519ca17780d5086aa5205a331c199c0d5e06bb01ae40be4063c459f1d1a828b29da50a18141b1e7d0897126623ff828b218e10c72850c050f03cf90c788645032223168f1241e09145c85f617020b9ed17742e0716fa81f215c30870946c30377cee1c8c110e128d8606ef8770c517423d911ee851645172285c0a440a4703c1217d85c082e3e1182238391c1e8d7e0360036e80e200da706d701b800de20def038a8b9380992099e443f0122109202de74341285c5198e067903540120546720a0616fa9f4d851722da90c728bfe028a0920d0c88887e11bb296003f240c9e44cfa2e780a708c3b12bd0a2e431ca2ee85bea07c857038b8611c1c8e0f46bf01b001b740da706d701b801bde07151711a132517fc05141241a191110fc1ec051bb22bb9565c23dd145c8b6a431ca26792ccc887e021f02e5c09109f1f12bd0b6a43042786d17fc05d602d0078b9172e0c3a064f21c511c5c8d7e06c3036e80dc404c92ccd0b6a43882b80071342da91b3c86d15365235f81b0c0dbf0707036f80c108bfe02eb013243c5c8b972ccd0fff458ba16083e721e094ff887104389235f80d840e0e038089e31111c3ffd162caabe145c8512051383cf90f1884c9025884d08b33416d1098484c142522462828b213640f04a74a0f190cc7068784e0844b8488820021a950d4c92e80ec181994199c2af6033a033bd55ec15900ad2b6723a3423d40553a20bc45fc100516d4ada304c72131923de2db446bf01af81b5e275511830209912ee883e05db854985172365c1bec06fe023d21270126e13a04d6508ce16d188c310d7c86c146bf01b081b2e06d05b3b06d946dba35f81b0c0d9e06cd8422423d43dbd6ccc2b5876349eac517415a05ac20fff55500aab41d8c0ec707c7ab50c46ca1e19156f0b57d1774060416bfa2cdc16cead62035224905198e04c142002114508485c6a5afa2d3436fd04c24260a251809602d6803e729e311bfe87004380a114908a28d7e036001b0810de088603c1236fc0dc806de46f905b446352a03031a416d10a6005c50ae11e1640170a2e426e2ab58200216d116d48ec615bc0114908a2aab54777a10e40f04aa7945ff0205d0e2087124be9210901afc06c20260a38380e020b8e060722ddd0be84ba609724696145c85280331018140f9c8f8f51b28ab483c322ade07630b16d56f00cce15f60eef858f07c8858d92ea8807a927d324c3ffd159c2abb08a306384635218d1184c699e184c913e42e63ffe0b6886384663219990cd28cc70667019a80d6806b906ab88ce418d48634430a030992d0418505bbc9b7c77f4403d0e20871246bf01b080d82887e145c89bb0f13040142a522a590a804a7e11ee8a2e431ca3ffd598c8b2f02cc816681d3c07dc03f0031ec18fc0ef6567621970149c05280294819881f8cacef42c402c5c1f568a7b59ad2b1715870aeb962d414591ffeacdd167083f190cbc2b1715870aeb858b68cce57d90a2e462f0aec913761e120b100fff453d8b3381f8c8b1707d5a299c151c8de64360037bc1bee0e160e8f855689ab21bc90de88d7e06c3037fc1c3c139745470a2e565121620595a2cb245278b2e0080288f749b1222b8115e2cae481d08ef8200a23dd58da88ae045789e8c477c8c11469c235a118125dd0bd3c100511ee8a2e42948403d0e208d7e06cb87e09115c08af11df051647ffab24d0cb8065e028d028e8147c0a2e564aa26ec0f128e7e58db222e02c822f3958b8ac38575c2c5b4667028b958ea2c79163d0b22146eead8a145cac640228a1149110c086f163e8af810a520cbf0330ac0f85172293c0a50b1ba57c8145a0ea20eab073daafb0757c28b90cc42c6d43a883aac57068a4f04ddac6885172b17d148e052605279fea873f0b17c1dceabec0f132b6d1608aafb056be1de62e1c1afa0b2822482643053e0ac30b262645067a500d0fff561b219c919ccab6d0667019a01a9c0b6642d28b13057e28fc655f60ef6831cab0f80c88a6c1038821c450e248d7e036001b080db206f2037d01c0493ec23dd0c72859a024203ead16361aa8426813898228a1149110c086f1607a18e558400644536081c410e248d7e036101b580db206f2038082639234a92b7118508c315a5c23dd0c728b2f02cc01668582e8d7e06f70adc42ac436e80df2056245ff0132457dc1e121f8c2b5f0fb506395604aafc10a2c8fc655f08ef68200a23dd0c72abf946bf01af80df207100807a16600b340fab42b022c983efc8a7e241d08f7431ca37b857e28b2f02cd03ead14ce2aba0c72864442c81f8282fb07af44cf4145913eca04a0db2aae71b6d0a8e43792ab9c6f3c17d83c0c3be91fac89f63c9709f656fb08f755c18af35121e0e6f11a708c1155d20e0e4707a1c211afc06c0036101be41bfe071006f7836d95d5c23dd0c72abac4597816680fc02bbe15e003bd956e8867246670a0495d94886056901e120a2c8b6a55d9227d809f004fa077b21e850f309e04110c08c7c9cf43f190b2823020f398784835a2a0246b5cae111824100511ee8fff55c2221a810d6086e15c581ce957220e5e55b68114508a4ab9348d2a4b110b4a0b6643522331c0e40a7960d778722871f2ae295bec2da9164c0a670547273e50a7c41ae0b2889720a2c89f6027c81ce91c8e8594447b0590460508f7424308c110e1086c206cd2b7c919ca16082c813c89249280182c817548ebb2afe87cb03db80f5207ca56cf045244378adc10bec1e120c14971e0ab127f51f570fff433823399198e066806a71e5987cd0ad9156c63b1a568685691365042240b204d8a164c14191124132495a42b5a8ba90e0e91a708c111c1c8e0f438428c7c1afc06c00361037fc1b5c0db608d2a26394614126b04afa29a82a4479cd1c1c870846bf01b08b4bc100111ec8fff55972aaec2566170d0228a11490f04878c421c8205d110e0481433ca331c0d480b67459b877583e443ffd563a867046732331c0cd0067906b78353816ce8b6651b10aa800f90a5c9136502c7896b4114910de078255880f8f868b219946b541aa10d548cc7066701a900cf497da0ad094960ad005f64a4b068254048d0784dd0f0e82c8aa7f84c728644263418e50b1c42121ffe8b6745b3216701674913e0cf406a6035caab087ffa2d9d16cc85a855ef066648082393825c0b8682d492c787ffa19e519ec8cc7033501a900d74126516cd06d949498db6851721418129e266e1c34870e46bf01b080e2007084bc1063946fd01c402f6619120ba42dde0d048d074663833380cf20d6f03532369831c23ffd0c7885a83f4905a80cab0cc643332331c199c06a4033d01ae51b4c28b90a144d0e0d9006d4268308f74517218e50a440a470513014480c88848845f525808f380797c40bc19c119cc8cc70334019e41ade9b4a1d8c0f9607c7a1e3155405c3647063ffe11d4a80511d70cc643332331c199c06a4033d01ae554cc2da9181c89ae42fa1acf828a02ff8d88c19c119cc8cc70334019e41ade0d4e02b408da47c7c233c48fcaa50551caa22145c8fff433101f39162e141e0f910a2e47ffa2c5c550687ce42932a7f83e421e0924361ac50d7512b787ffa2c5c0f9ca7a713d1a79c843b178682f8030b832541894f03c16213d6c28b954ec89bb0f050400428b228b90b688fff423a0a85d19740cbb032f014681474126543e7285c44f6a16a506b7a1ae10d748cc70332819a819b60cfe03450346819ec2a3a44a30a8cc1f1e84524228a21bc08300782440ba21dd0bec292602220211c465084890e91a1e313b4e9d0a45ff015a0484c05d107072920c133e89e606bf0142448be3cfa0b6884c244bfa7e690b8a2a3007c7a1149256604393a8b0400447b228b9524c08174229211450870082f03c12120509d405f60223015a00f2aa44103c62977c0c14850608448383d0a5493d23f19051647ffaa0950b1027ad03e721628162e07c854c6a1a091a0c8d0743422331c0cca0cce0334033180cf20d0f0354035bc0ce80d16034701a881aee0672069301a980d6c233914d78a77c5016a9ec46138281c18cc89cf4ade2277d0b8c23d90a2c863847ffa18f153c005b251ed02cfd09c00a06048b89ce948a9de2847b214590c708fff454d0a7603a96a67e11ec851642da218e11ffe89c614e3016c952600481548a828180c7892ac061382ddd18cc86262b7908f6428b216d10c708fff42d70167816760481431e2287c536aa32a05bba99ec3f4885f9343104600be72185418cc84e9431204e0847b214590c708fff54cdaa6790948299f42cf02cec0902863c533d8287c18cc84e60a43299c1fff0fff54480776c2d9410015326a88c040baa02d138c045142221cea847b23ffd0b64a9300240aa4553bd4100111ec8516431c23ffd521e2952119c874c90982894602580a13c52be08174663219910ccc8cc70332833380ce00cfe034881a901abc0d76068f819e80d7205b2549801205522a063c42820a594501684a40613a91c82da24ab016ee894e425a02599088c28b90b688b6a44b50259c09640b77479f21e31170e04a402390144546ec23d90a2c863847ffa1aa10d5286aa46aba331c0cca0cce0335019c00d2206a406af035d819ae0d2e033d01ae40cd205b2549801205522a063c428204acc1ffc292e0261217780c62a45a11ec892708a3040054948205d128e1f740f0529260260a2eed492c5f3c200423d91ffe84c142ef018c45238048142d4829dd1e9c14590c708ffe148a818f10a0805f20c9508f6428b218e10ca80521424604528200223d90a2c863847ffa2cd80b5c28371467a100851a6a8ed0260a8ce50c6206a8435523559198e0cce0334033f80d140691035c81a243abe8917048d82cf80a42863c450d813811cbc28b90b688b6a42580259c0964096a04bd83cf90f18847202888a35416ee8b87025201e090f2a8506046707728170c8c5b0ae91e3b83542331d194474c90d508cc7033817d282002100511ec88f7431c218e51ffea885435421aa50d548d57466381994199c066a066b0346c0d220695035081a041af606b903348205d104e288c04bfa13092f1805de03180a2550b3c0b3b0240a18f1092023df064f819550c888bef03c122fac181c8e0e4384235f80d8406be06cf03668104c90890244211c53c5c23d90a2c8638429888f751f3423d90a2c86384ea58fff847b214590c708fff44a381e093a967dde0800a3390e9921305128c04b014278205d198c866443332331c0cca0cce068d81a440d6406b4034081ae450ce85b4431c23ffd16d604a403c127ddd0b3c0b3b47310a2e42da218e10c728b77425a0259817540f3e43c62319908e40511030883238185e863c44e30327c357687824322235f80a1278aa145c85b445b521294128e0b7743caa1e09173e04b404b3023380a0c0f3e43c6214443b940b8642fa018783e3a84ee4844a4834374410010cf2867a4663833380d3206b2035a019980d5423390e9921e0946500817420c0251c30d07dde503a8679433d2331c199c0682035a01aa9409c3ffd50308cc7033801a9091441aa0500c8cce0683835ac501485b4519c874c94d9886344260a1729230c7ddc3c149ff03e74331c199c0679035325f68200223d943782182090305b4426121305445084a44efd0a2e53f3a291c4fe8278c02c885e811b7416393a1c37fd0e028e0646bf01b080d880d9703680361d3eb417d83f54899b53af84c993efa36790da08d7e0361038680e02278c46dd27d553c6237fd1c0c8d7e03620365c1b0e05912f7705912f5f235e13e8a16442f405f5e0b22063953e2a37fd1afc0ddb0385038682f480c6f4310a326d3dcc44ed1c34870e46bf01b081c5e0dde0517218e54f7287824284a794851729e9c295417d0fa7414183c149e4828b428b91c34870e46bf01b081b3c0dde3b870a2e53cb89e8c4f5085264f39279c45172291c21129dca27730d974367235f80d880dff03880387c89dc439408f284710880044e489dc9e293c641110088c9d3e0c8886284bc3067046732331c0cd00d6f0693947889168b6a823208ef86ffa1c051c0c8d7e036101b101b2e06d006c397bb828b2286c14349dea0cd284b403350355c5bbc23d91ffe86824683a331c199c067906a3019c80d4c04814228a11491234274f42d9211145ab410012d4a2171026121305128e8c8a0c3808ce120e063690b906448f4e8a2e847ba28b90a2a0a263a5708f7451721488e96c5f6808d02bda08028b6a42632263912dc04b624cf0400447b233180cf28b4245a28dd20bec05681287221f8087c94d60bec38fe27c8346a4dcc089a1380212f04e6808f7431ca573d13fc09ff028001404120e063e09c0168d847ba18e5165e059802cc8321c2bb006095394078485b52173017345af616d495de138ca35f81bf40dff0858a1c390d8407080305217d0170c8baf02ec139b8200a28b91b2e0df6070d042c50e008701436001b081bf606de13820209908cc0578423d220f8107405261201899a8238815082c342a590a6c9ada4dfa8ef6537d078490f6a3bad0f008b6a4b7c031bd18dca6e846ffa35f80db20dbf070701319131c860a4304a1764095005f60b7d9018916524aa895bc1af91b0e8d7e0362038381c340e0627bf26db46a7219a019cc9b4e1ffea6d60567055311b4c9b4428b419e5198e06700ed4970d86a72369828208f51153c123a1ffe8ace4d7f06aa06b5a6bd86cf21b410da48d7e036101b101c1c070107139e088360a761091b478643b6e233918d506c14ec21df2828b23ff809a2a6aa134d040142a524c9114fc400a0802909811ef17c20a950b1b2ea9040145b52296c0a5c1522143c17ea0a2c8fff43b2a76a0126c26635334899fc4cee0eb642fb098301d6e85b44be9a10b810be0cc64332219990cd28cc70332833380cd40cdb033801a900d680cdf0687019e80d0a06b906ab818d1131e0b7745d385d151754044e134d233946aba19a80cd25f4e0b6886384354035bd2d045f4d0c708fff466321999198e0cce034881a840d4806b4035c831a94cd018d24cc228ba0c240614031e28f400ca216c6145ca66044dd8eb6828b23ffd1d6c85f6130603add09b02649049b028b94c568bba119ca18290d508e0f466381b000ce0069103700266d0a4c9916145c8a4e0807a7aa44cdc23dd0a2c8a2e431ca38391c1e8d7e0360036781b54071003700266d099c85020291014200a12086f0290a12210c88850c044f23aed110c9132080085b4431c284e84c1c216c11d78130909828966025902ddd0d508d574663819a819ee06b2035a019a418d4881744a38106408300c2f464783238091c902e0800a6000b690a2e45ff097e80c108e0e4707a35f80d800dc70370026ad0a44266e479204c24260a1728094a04b23f4f0a2e42920403d3a0e26ae46be3ffe11dc89e713b50def0aad25920a2d0516431c23ffd0d688d6b52cc29631198e0cce050f014381a8c0d6f035302d584b9818f217f6766245b218e61bbea3f546c3017800e128c120b688638433ca19e919ec8cc70667019a80d6806aa035d018d118d48c274b430b3e0b630a2e45f5242986cba36691afc06c206ff81c400e1025763c11040144638276913ae88ee4ee1212a80b420826448fa10a1213c28b921121dca4bd7a283815fe058012d40ac68513014a9141c0488446f0913111dc84654ae908f74517214a913d68a0e207d0615031e231185bbc145909f004fa07a3a492079bc2398824c14591ffe8d6b52c62333809344bae0a1824755236835ad22ac0cce25d708f6428b21ad11ad68cc70667019e41a4c11562143083e12bf0dee52520def8200a21ec168c091f420f1ced8312863486c3a48d90d880e0605b52178924ac100511ee8701470321b080d8806d006c3a5648200a23dd0e248e27436101b100d8206d20413211282444100511ee8a2e45b5218e51c1c8e0f46bf01b000d7c06c606cf036e80df20dff038801b80104c84884264895210bf80bfb05c32191109525df608028a2e431ca94f90a4c052202848191147fe8b5a3ef108f745b52266d0952125605c322a18158c849610b50401447ba28b917fc25274707235f80d7c0d9e06e3820990910844a025b1d728607a1788f1a428b94a1c852405270403d494287104388a1c491c4e8bfe06bf01b000d8406c40f21036fc0dc806c103690267d496c1256135d2501124e292650c10860a46bf01c0517fc05e606df81b083ef886de46630401451722da90c728e0e4707a35f80d8006be06cf036e81b8e06f906ff81c401c5e0da7037001bc41bde07151257092f049968bfe126b8267d095004a9092b02099170c9e6244d7217880a281f92032221565193c9f9345770538847ba28b90c7285220284014240910864451ffa2d68196e8584158d040145b5218e5099224364a0d013390c8884a8025482fec16b4082645c322a1856341005496c04c9121b2133908946a1a080288f7451722258112e08264244212a121441005145c8a47029302679133e84c942540495817fc78ea1afc06c00707a49c8807a92511c4c84c946c30dbe86ff81c40201e0b6a4304218290bac05e6170d0a2e45271eab831c21a090d088cc70334035bc0d6c0c6a431a218900c4c063c43091fc285172907831cc23dd145c863945138145009108d9e4369235f80d880e0e071386c40304410b02b0c16d10c708c6a431a21854184e06240313217082da219e50cf48cc7066701ad00d540c6a431a218540c4c2dde12cc2dde17542dde097427ba11ee863946cf01c4048aaa3fb09110fff45ad82d1c10fe15660c7287100717819110c527fce331c1a9211ec863852228fff846f240086eda377d1afc0d86038801c24f0dc2d38169e481209028b4f0b630d9e51f7a35f80bf80e0e0c1108f7451721488141c0cb745ad0488847ba28b91c1c8e0f46bf01b001b3c0dba03700122109920508133d216c475f0a0f3cf90508133f05540ac50dbf4370235f80d800dff070788f890bf818220cc00cbe0c890a2e42952276909e8138a17de0bfe04d3872185b5218e517ce0bea3a0b08f746cf01b941bac048842709e9b847b214590d5086aa4663833380d22067a21430bfe09931f7c3f55108911dd0b5a0931063946d501c4009308b5a0c890b6a431ca2e193f549ceb0e030ddb46efa35f81b0c0dff0384a3e286cf21b411afc06c2070701c051f1430b82b842f9c30548b2c34141205167ea3df0324852185b528c110bc82e1a0a2c8a1a42c508f6448b8246841bc14590c70863c459fa286c140c1486254e145a11ec89270249084f847b214590c70863c459fa19481236148611ec8516431c23ffd0d048d064683a1a11198e06650667019a01ade06a2069301a980d6c0c6a431a218480c7886510329016c50a42891b167f08f6428b218e11ffe86824683a1a113f848cc70667019a03ff88d46069301ad80c740c6a50c08323c191c052142d8a12505ab4846431e413a0e91c26ec787c31bd459431ba1ffe8cc643332331c199c06a4035c82d9d46c42d9a1ffe86a843552331c199c06a4035c82d9d16cc88f6431c23ffd169c0b4f24710a2e42672267d099285223c5109bb0f0b0bea05a30559870721c211afc06c2038801c380b2244ee11ec84524228a10e1191c23d90c708fff49329dad8355276dd199c5e1e11ec863848ad0fff8f328b67859395cf87ffa10e80b3c154a163e234d4388286291afc062a242f051647ffa1978467285214ada86a88e2086f2858f88b442276942a3fad0d87480a231a86ff8b86828b23ffd0cbc05214348a3499198e0cce03540341c1ad623383a650418102f14010b6905b44fdca1728635414591ffe85214e898b678264941a86bf01b080d880d97036081b48bd7c129408725f7a0800867003410114508481306111c12060964205e237c8d7e3a510e0e4384235f80d840dff461b06be4360a35f80d840e0e03891280910c046f91afc0710094021c210d840db608d2a86444c7410050a680957113585488200a50b45b5418254326182a08028b6a470721c211afc06c2035f037fc1bce0a9642a5214d014d40b8642a08826915e81ce80fb48f6b039c81ed81d5e0eae07eb03f3824ca8d6f435d2331c0cd406700352033d917045f089d9c18e5459e07d44ff9042243f0422d70304a40c4305438390e108d7e0361037fc1bce4f8e44d018e63ce2205e1ffe8b3705670776c2d84331c34648a705b542da90d7c8d874fe4a35f80d880e0e070d038180c128c6f514d0c6e847ba2da90c72a26a427e027f813fe0500072701ca01d0c0744075f03d7c0f68063e0932a5a940d7086b94332833381a340688114c8895c16d48c6f4637289311bce86c20384018250c148baf3ae7040145b5237fd0e008e0646bf01b000d8806d9037401bc80e140e1a06eb8361c152c854a4637a31b90b9c06220310a2718137e226f0775a89d81e76a2790413210b010ae27aa0802883e023289d782002100509e2896702a00205d104e209a080291a544c7212a80858209a0c72a25c46ffa1c051afc06c20707038680e2406094305231bd18dc864c20c10b6a511ca35f80e2022514387238790d840d86038401bd08cd431bd18dc90851126258b4304c2da9152ca2320a9522440803040146ffa1c052344462e1c3c8e1f48b8a36180d8806f40367116385b5218e518dea23018dd0b6a437903868152c854a4637a31b90b9c05da170d0c37030d10c187ff088401d4e07de03f521648a30c1001098284c244b38251c40bc1825432a182a0800885b44230401436c81bc8098c8a9642a5210b0946c1af91b0e8d7e0362038188df4383939f0879a10bc205e080288f750f9a22b808b004850243012081d5e8592031ca3ffd16b6218d0304a18292e088e1a470da35f80d800dff0388037dc1bfc12800b84015e50c9c169211eea1ce44870243c0e74859210c6818252e088e1a46bf037fc0e2041021c1c870846bf01b081bfe0de7437521d210ee235f81bfe876a080286f243a321ba43792379d1afc06c2038801c2020521e263be41e26152c854a429b1f9890d7087011bfe8e0646bf01b100de40d870200a2c6c152c854a429b01500413486cc0f6c21b9058da1bb846b88ea894604a3c200c1af90d828d7e0361038380e2441020b2421af438421b08ae9c8664304c3f190b2415d80304a866508028dff4703235f80d880d970379038681b0e0c6f454b215290a6c0aee04132215c23c442c51c3c8d86037a132385f5817d0fbe42fa817ce7df208028b6a425502558929441d4277e91613c850b6a438821c491afc06c2070701c0420d6182a08b44a1a0b688638434121a11198e06680354035bc0d6c063c4635218d10c24062516ef05663d2705fe1357147e0a2d0b77431e21aa9199c1ae60b6886a44fd986a6847b214590c708fff424a0287c297c16c60a1c25ae28001ba6080085b4431c23ffd416a213a42dd0305c1834073603aa016d80b701e4b4fe101ad11ad48d6b426121305198e06650667033180cf2066e067f81a780ce40d2603530814d40ac0b3a059b8205d10ee0424113d0400447b216d11ffea12242050115408ac08071086235a90d6c86650334033fc0d2c069e034201309421a0ae642b922e58166e14ca080088f65085210c810cc08061086235ad199c7eae0a2c85b445bba12900a0a0521450f0286c4b5c14590c70863c42881585830a1d7586352185103ec16d1413e2101466381a080d6804c1431a22ea9022c18e1198c0679034e01aa01ade20d3107b831a9416e7826080085b447ffa35a91ad686b64332833380cd0066e034f019c80d4c068402d8a13090982a0dc040ba25a80848202f05bba1850172c0ae74f33889e8200218e11ffe8419041b015c515ce8ada4613104b8200223d90a2c85b4431c23ffd1674059c0240a18f1143e20b746b5235ad0d6c86650667019a00d1c0d26034201485098484c14282a1290128e1fba16ef063446232045828b218e11ffe8ede0e9321a091a0c8d0743422331c0cca0cce0334035bc0d1c0d26035301ad80c688c6a46130185902e4100111ec851642da218e11ffe8a57052d03e18080a0b6e103ea1ad11ad48d6b435b2331c0cca0cce0334019e41ade0cff034f034980d0804c244a72185815cc8570448b813940b3880c60a2c863847ffa18d118d48c26030b081a4129c04c24341234191a0e8cc70332833381ade068e069301a9902e414590c708fff467f233fd0d008cc70332833381ade06920352834780c7886520328814850b628b3a0a0b0400420c820d85734100111ec851647ffa16c50ae48570420d0253908bc04e50240a1250290c403cfeb423d90a2c85b4431c23ffd18d4a00b430a030980c2c0b3a05bba1aa10d548cc706670346c0d22067a035c9d498240a751831e423d90b688fff459b8802d0d688d6a435b235b93c328cc70332819a00cd405650663019e41a5e06a8033a01a680d3c0684033c075f0152e0b774261212900c280b9602e48129415ce8aa6424508bf82da218e11ffe8634463521850184c0b77435421aa9198e0cce035201ae423b416c60c70868243422331c0cd00d6f035b018f1188c18d217f632de1b3c9172036821b490d8406c403808389cfeb4772820581fe04844a36790da48d7e0362038381c4e4a02145c9dca0295240b01bb68ddf46bf036180e2007092501102c25010401451722938201e87104389235f80d8406e80360813b908ca209a0d7c8d8746bf01b101c1c0e060816060a82da21a090d088cc7033401aa00d6c1e4b16ef096a102f05b443d703d9826ce869146932331c199c06a80683835ac16ee84c145d506348339089e8f218b6a8fd2818b82c2c205d3b9831aa11ce161a0c708d6f06bd0195431e423dd1ffe8b5b02ab22abd123c2d1e1ffc7542144c191214fc209a3a2a749a0d380d3f02b6057e843f091f831ca21f8168c1f490c890fae45931c1d847ba28b90c728a27028a012210c8888c7043f02d1848fc1c490d8411662301116623291322481d047a85b5218e517f605fc3a0b0857158d1f0403d481cb0145c8ec707b781d241f1e85f60fb6214183cac28b91f2e1f4d452383e6c0f9407c843caa2da90c7290894ee5036790da286d246bf036180d880dbf070701c501b7c0e270607279f00c8885fe05fb81324170c895a13370f9b03e501f213e881e5639e81f0c4360036ec0dc078be119c1f410f969f34847ba28b93e189f2c0360030391b3e0da70384a7b001b0c048846ef9f05831ca19113cf8871542b401b001c1e182a3d2c1c4216d486394f862196817ee06c00ee51e38847b218e11ffe8480047d031d8f72414543cf8191209dc8a2e437421ba50dd48d7e036001b081b7406ee070781b840a548c0e44cda26a8264c1448244428b90c7286ee0707814a90cb4303a091085150a550a2e452701984197e0f970f7ea17d87c7c23dd0c729ed20f76214000a02076007a781eb11e4c8f564f680266d0dc286c20375023384ebc3e3d0c728f6f076383e6c0f947b96119c11ea3db8191226ce8692434a219940cd406a206a782cfc5b3c1c411c4c8d7e06c3036fc1c1c0dbe0f680266d3a14132611ee890e3d6307a907cd81e5516d4895a0f5fa35f81c1c07ca0807a1c490d84070105c3215a00bf8303e10fc714e0e2007ca201f0dbf4370235f80d8006be06ff81b6895bc35f80d8406d9036081c0495bc100511ee886a021b0243c0e70099e4807a44046dfc28b92112169e44c721b691b6c9e7a436001b080dc00dde04cda26a8295423784f5c2da909520b8646ffa35f81c1c05680c151e8f08a30488423708ee8880864487ffa19c119cc8cc70334019e41a9c125016cd0e0e4384235f80d840d9e06cd12d58707a4af04cdc168018761cf726f105a026f11ac5131d06d9436d235f80d800dba0370013244cdc17d815ac182a08701206080088eb4f36020bc44fc23d911d688ea422d01244240c23d9091421de1ffe867203531227847ba12210892795e080088f64475a23a93c4c08473a610b674f238b66847ba28b916d486be06cf0371c1bfe0488492b02e19144e0bfa135d05b4431c2305c0c18319e1ffe8b3a02ce1de2831d05fa85c3237fd0e028d7e0361038380e24100f0c110dd613dd09ae444b0826837482e1912b47776211e191216d486084607a403d0bcc74120992267a16d485ec45c325d4838242fac0e28327a17fc26ba201e14aa11d69d3811d50a2e431ca1c401c5e100f032222fec16ae0a26196f06394807971c87ffa1ad13bd235ae0c708fff459b82d9d0d4886a64663833381ade0d6b031a231a9188c0c260c79100f20810fff42d3014e857dc37fd1c0c8d7e0362142285b5218e517b605ee181f0ffe03e623ebd164c1a73357108f7448701cb10b2069120b20687a0d7c86c146c3a35f80d8406c4070701c481c0c40a6198e0cce035302d9d16cc859e059d823d90c708fff433c835bc8ac418782774688c35f423d908a48451421d0249c240c2c78d814403c17fc1d96181d1dce1fff0b6745b322cec825c2d9d24182d9a198c8cc70d690a2e46ffa1c051afc06c206ed81b40211214aa16d4863942e60193061f41c411c4e8d7e03620365c0da4108911df08f6431c23ffd0d5086aa4663833380d48067a035c82d9d16cc859e059d915885670fff826d051687ff01a081ab6097f4260a12905df441b4635c23d911ee8fff459b01678123e04814248048885ab8cb785670f8f847ba28b90c728beb0322214500a54850804cb01221112e135a159c396a1ffe8ace1f3f0fff456707788eb8940f8360a5bf0807c1a910d4c8cc70667033180cf20cef0200223d911d688ea445b822e8e9a42238e85c18584a746d5840bc17305c34289c4d74100111ec86a446a72331c0cd00cc6033c8339808a48451421c810e8111c04450240a1d780f4a205e080088f6435421aa91aae8cc70667019a80ce0067a03348114509028887102f1d4c139f068206ad85e30177c130a0cca345a0b3c0b3b0240a18f10a0a0a1f0a430400447b218e10c7896a506b7a1ae9102e8cc70335019c019ec1a7408a30400447b21170116c0817446b048182da261182614227d0914118a1676192a0a220a27024421388119e276a0e2048a6088a205e080085b4449f1d0f82da2130512fe8b8e129d0b6a4577a15e10b9808ce187f051646138281c3254145909b41dea0a2c84da0eb10d4f433506948228a1114bbe410010b68849e04bf87588222972b85ff1d0882d285b282b40c0f837221b00388c1911170c942b0e250b6a470721c211afc06c206ff8379c170c8a7f151d171f155f0d7e0d7d0716457b21b0837e428b90bfc05140607214a90e128d861bbf05680ab305090c890bea2dfb1cc40e70a739039c40ece07bb1cbb83b003d3ce5dc737ce6c41d940f7272ee145c84dc052781c881e2e0eb70e1d078c8e6b07314e5dc18e51d6e8eda03b883b1d26448ad603792379d1afc06c2038801c20201e06094305217f881846c047b7c100511ee88ae045783a590e988749423c240e8991428b938a4072c07cb83e6c0f1887a903e423e3d09b8121b0a0f0729d0a4c13a4084a04b591b3486c20384148d8200a28b916d49c8145f382fa8170c8bfa0e46235f81b2e0df6070701c280e2812d64304a30fc0da093a4455502aac0d840a47057b21b0438ce483a145c863946cf01c40211212d64322236690a2806c206ef052a85b5271d51afc0d9e038804b590d988d9a436001b080e2a070838d30b6a46cb838380e2812d6460721b4917f406c405c32389ce2bc1b10713c303938ae40be16d48d9f4368a1b490d800d86036201b901b7c0e270e2b82e1917f4162c4607217d8264418e517ce0c0e42ff134e82d0891f847ba28b93884890e039a01ce01cb68e5e439124c8909b806f246bf037fc0e20100f27571c3f38730d7e06ff9295851721370149e0f16078da4c0ce034100511ee8a2e431ca7074382689ff028081eb11eac8f16499121bc91bce86f446bf01b081b0c06be06e381c201b361c1e04132119808f485292e150bfe2c590b6a431ca2f6c0bdc0fae43e8a4c8915ac0de749fe8c0f8baa21f651f4e97c226450401456b05f0826aa8a9642a52381914d4054024570f1a49910f1b8379235f81bfe071008079295854d068601ffc1b9f441386d1c37ee9b580fbd0a2e47ff06fa01cd60ea703b701ec80f84077c43e623c79136e1ac50263225b8d5c428b937a2072c03a483dbc1d8e0f9707cd83bbd0f1887a903e42137808029b020d6285078234a84b6041322ff80d7c8d7e2d2908f7451722da90c729ae40daba1378375c89ff028081ca00ec00f4f03d803da80f588f164dd9a12d80a8011a5436ca1b711afc06c406e3837fc1bd409ab4bc285498200a20990d7c8d7e037913568d808100516d49ba7449f838ec34cc68aa37481754439a1a22839c05f089ab41005243611ef35d7040045b526dd0343a0817466321991198e066503380337c2ef8045142242221809201b7d4d9306d0936fc85ea02f2817841ddc0ef7077d81d640ee88e3e05c3229ec17fc05692e9907a936790a2e4dbaa6db535501b574d7206944348869961ffc6dc21ffc04200da386dbc0fbc6c3e145c9b69039601d241ede0ec7359d1aa80d7206d5d080288f7451721378353e872803b003d3c0f600f6a048381eb11e2c9b220f011aa80f950eeb350b05b4431c23ffd088a045143382331c1a6c06a806b782ddd0c788a7602d4017e055d46c9836806d0a080084524210845087ff069cc3e646cf50f5285ea1dd71b3105b521cb00e920f6f076383e5c1f360eef43e4217880bcc68ae16d485ea02f2817841ddc0ef7077d81d642f648e3e073d9a2b87ff01f791dec85ea0f95100b436ca1b691b6e86dc46bf01b001b0c06c4035f037fc1bee0dfe06cd837a8104c93a027510c0e45f58644851723ff80fd20e6b075381db80f6407c203f201df11e3c8f0e44db86b14805c100511ee8b6a452d814b81cac0f7642a4a1bc90de88d7e06c3036781b361089023d211e508c8422a16d491a544c7225b8964c20990d7c86c146bf01b081b2e06d025ad040145b5210400822075203ab01d311cf68e7f49e42365d0d988d9b46bf01b001b0c0dff0bc8a36dc14d611a544b70b8687cb83e6c1dde878c43d481f2809bc1ac508058782851721b651b6e926046bf03618093806be06cf0366cbd7c1b941bac04e113d50b6a47ff01fa41cd60ea703b701ec80f8407de03f203ebd14f6121b0be111ea86f521b1036e423dd0c72859802cd01e390ad20bfe053d84fac9ab428b934881a85426f06a5034cc040145b525ee83454893f3511040145b52296c0a5c0f7643e001f141e2e85494a0f0379d27fa5c2a0802983c42540826851723bb81dee0efb03ac81dd109b85d5211ec86b446b5a331c199c067903390114908a2843a0443848187ff039ac1d4e07b203ef01df1179e68d60a2c863845178281c13cc86240c7908df0200a23dd16d49356437921bd11bd48d7e06c301b101b3c0d9b036e04224091091a5423d2128008c80f7626c508f74517218e513fe050103c023c5913760bfe09ab213590de48d7e1b8f0401451723ff8103c081f039a039ad0e70072c4390238f90bd409bb2ea91419090d932385b523ff80fd2076e03e101f900ef88faf43e622f1c24362e1a145c898e4930236dd09380d8606cd847986bf06d987d7250649ab41b651afc375a0bd45d5208008817421823319198e19b20a2c8a2e42da218e11ffc09f60c202679d182c0c1703060306c1cde077003da01f100fc007e603f423e691e3e8f3644dd867d110be17d346632331c19ce068a035a0319912fc04e944e7a2818230467b5110c0569053d82ff82ea8974c205904514339233381ad60c6645dd175482da2624431d68439021d06510333299af42520672533aa04514338219c9198e0cce03540341cc25c100111ec85b442120221c09028679433d2331c199c0682035513ff8200223d90a2c85b4440ba33190cc886694663819940cd40670034101a440d680cdf06ab8114508908b77449302eec0a4284c1427302ea8633410010b68998d0228a6668102e8cc64332219a5198e066503350339c0d04068a035a01a041aae04600bc6063b85bbc664847b4100111ec9957040ba661c331a04514be92221c0d048481466386798338219c9198e0cce0be72341cbee4100111ec85b4431c23ffd32c412fa0228a12050ce0867143392331c0cca0cce067d834bc1ace0cff034d0341c1ad60a9704a722dac0bbc05ca02e482e5809828c66454fa259c084a0c4e42d70194824ac100111ec84240443812050cf28cc7067f01a08129c85de098308f6428b23ffd198c86664663833380ce00d1b034881a900cf404514240a249c124c05b24290a2cec282c23d9145c8ffe021705f4d11360cc6433221999199e8669497d0331c0cca0cce0334019a809028ce7034101a280d2206b40675819f80d020d2e06ad01ae40d120d570230014f032280799079b81e690f280eba07930391c0e800f2e43cc01e5513761754490d902c828b216d10c7098ee05bba2eec31fa897a0c82831990c4c0c460270018f1140e13a20a2c8638462f81398184e0bab4290a329c31e414590b68863847ffa130109680baa02700236c18cc89ce4613828bc0c7885aa092b05b445b581290c5dc23d90a2c85b4431c23ffd3158842e042f85f4d198c86644333219a5198e06650667019a80ce00ce7034101a281a360691034a81a640d480d5e035a0337c0d020698035c8355c08a08a970224211f0124e09260230016c90a428b3b031e21415316418b545b5817780c2a04c04274a319909e025ae1ffc0a6602f8855182da225f8312604e605bba3118633410010b6884524338219c50ce48cc7033283338198c0d2f035401a681acc0d0706b582a5c3090989305bba2eec0982896a040ba251cc34416d10b9257f6080085b4431c23ffd30b2185a0c2b811490ce0867143392331c0cca0cce0663034d80d500d67067f81a681acc0d0706b58612130d0094e440ba2dac0bbc05ca02e482e58088a04c1463322a9d12ce084e0627216b80ca02aea080085b4431c23ffd094a083605bba2eec09828baa0633230bd0c8c0b3b154f17f311ed0400421c982182da211490ce08672466383338198c06a8068386115309084a405bba2eec12d413060b6897de4bc617db82002205d2f3c894702ef17de875b183e8ac517d383c081e0908028a2e47ff039f80e400efe4783a1e181e1c878803c201e000ad20a7b05ff013702ea8902c46ffa38192e988d7e0362022580de40d8709468a8f821d0600c30368445040ba5c24bbe4100111ec863847ffa4dd025f404514240a19c10b520cc702d92331819f60d3606b782a6c1676081742ae22add0c78842606539420847b216d11ffe842e0be9a226c0cc89374097d0199409028d2e069b816a40b648a9b26ef085f0be9a33190cc88666466381994199c0670067b81a540d3206a406af0351c0cf40698035c81141111c1771090304524aa704c282ef04c282ef0b778200a1078107c13ba0c728c6f463721868836c4bc820041001085c097f421204518200223d90b688cc6033c81aa0102e848145bba10b8110e096a2aa106f2437a235f81b0c06be06cf0366c21125ebe0d7c86c146bf01b081b2e06d0084484798bc4863987ffa1de5162e1dfa080288f7423ca11e911be047102442231841343ffd0e988b171d5f06394637a31b90c3041b61c3490b321cb040042da25df10ce08672466383338198c06a806838205d16ee89472f190401447ba22b808b00482259905b4426122e984bfc32bc0cb216160d7249961176123a14d640be17f606094707235f81bd606f902a617758284899b8200223d908a48451421c810e8111c404e16ae2afe14ce4baa0de40a7b151f05b4431c23ff81ffe859e021d016c908a09760054b815410aa485c802f8a29990c74058916ad051642da218e11ffe85a8055b018f10aa0855242820172025e0123a26ac974e2e230d7e1bff102c09ab24ae90de49101201f07004380a1b000d8406fa037b015302b0c18e11ffe8b6745b3248f42e7a85aa08ff172f847b218e11ffe8481459f0246c1234063c4228232980ca804484269212f8b52c23d908f80927043b84508200223d90d488d4e4663819a0198c067906730205d0902843808a5060a46f7a1b00707c191117f6182208008fff4663035bc102e9265021c82d9d2626114a2574935646ffa35f83794114908a2843927f10bfe27bb158a0ce10b6a431ca30d80c32408e0c728c6f4637242c50c320caf0380a19110d841c4a113416d64b79238691c3c8d7e06c301af81bfe5aca080288f74517218e518de90b146ffa1c0128868d7e036001498093806d90707037ec131c91a5442b010b02c8e857608a0816190c148598026505ae4a0645b351bfe8d7e036b01b641c34098e4637a1870b4ac2da921628e1b470f21b001b0c0df706db82639234a85d905c3230d8173c16bd03c013d1847ba18e5165e059915df16b10858a38691c3c8d7e06c301af81b6e4ade08028dff46bf036380db206f2022004695133c842c0300815283d4c1459198c86664663833380d2206b928f105f60607238390e108d7e036101af81bfe0db6256f0c3612bf0b6a436b01b641c1c098e460722e6c4afc58842bcc164f4b3b05a190f0096352c810b6a43c0258c52c70963506bf01b001bfe0de6070d82e1918de8c6e42ed02bb80a921ea62bbc16654b37042c51c3c8d86037a04c883d4c37fd1afc06d6070d031bd186c095e03c0217d84cdc28b92ca68dff4380235f80d800ddb0383038381c34163106fd814a918de8476061b015d817dc450a21628e1b4360058e03c0458a52c9096470858a387d0d8806ce2c89164346ffa35f81b2e047108f107804b1a858e50bec0c0e4707a1b001b5c06e004af099b8b090363c1b5c06e02c5d0c3602fa031bd2854303a1b1c06d606df81100a4144a143844100509ac842913570401441321af91b0e8d7e0362038681c0c433e08cc15d80af3057912be4161003c0217d82c16840146ffa57f11afc083e06df899a83600386c867c10051074078042fb057f02be606094867a386d1c3c8e1f4360036180d880df706ff01bd00d9c13a00f530b960aa30dff46bf0365c1bec06fe070d011e123ca8b0618dd104716d50b6a461b029b817ce0b9b02fa031bd1c3686c003628363c088420fe145c89bb0f010401460721e012bbc099e420e099b86dfa1b811afc06c006ff8386c858c38390e108d7e0361037fc0e1c433e1afc0d97023904788a9f057310e7050a2145c8b6a431ca56d117b605ee039a05708181c89bb0f0d0e0e4384235f80d840d9e06cd12d6834123419198e066506878345809c0273e198e1a46080288f74517250fd10d4086b021b021b80818040e0483055702aba11f509df811e508f488ce0ab00431d1c348e1b4387238791afc06c00361036181b5e0dc7037c8381c1c5e0dae0370037dc1bfc0dde06db856252ac2521e102e8cc7198d06394322218a017f65612140e1486145c8b6a431ca55d509bc098e48d2a303917360b8644afa2edc132e052a465b0ac7851722da92ac40c0e4304a55a10b78156b44bb2145026b41771160e13dc0e410b6a45c3230d828ee858102c10ac78517226ec39041c411afc0e1a219f10d50c7306394aa2055491bfe8d7e070d031bd18dc86190314864488fa811c823cc114512fe867246670d0786b7a4c45198e0439033804fe0228c2da909704b2a0e20871246bf01b081c34070127cf0401447ba28b916d48a4702930293c28e4886a0435810d80e680738020601038294c0e3e4a5e04efc2a2a8e1a470f235f81b0c06e506eb01c401b6e098e48d2a546109700b8644ab0138408e409eb431494ee8a6c8542c29f2303a16d48c6f46372431d186c071045c3235f8176c06d9234b0639470d2386d1c3c8d7e0360036180dca071006d701b801b6e04e20322226392700141a05f3095f85b5242c51c348e1e46bf036181b5e0db708d2a176417fc25de16d4863949f3a38691c3c8d7e06c3037e80e200db703222469509700b8645f3030390c148abb02af0315c08e42c3e218e8e1a470da38791afc06c006c3036bc1b8e06e50717836b81b6e04e204c724695270014c542ff02fdc4bbc2da9181c84d605cd825dd12be8b572789063c48a186a485b5218e51bfe87004380a35f80d8006c2036c838680db006e403890469518de8c6e45db018640c8886290657813584bbc12f0293a8dff46bf01b581b7e0e1a0637a1870a41c47d4219e8e1a470da35f80d8006e506eb01c401b5c06e00a4301c95291286290239148c82b41280823c227ad119c13860c7286444a0d072084ef013882700072045b522669133c8b9b12bd06824683a331c199c0d6f069304994290c2da91ffe8b5b05f382e689ef42da90c72942809e8842251b3c86d04369235f80d8406c4070701c041c4e10c745ed817b860743ff80fd20e6b03d901f9027a214580a1fa5120844c1005145c86394294832f80cc00644438821c491c4e8d7e036101b101b2e06c1036912fb836821b490d8406c4038093a986ffa46ed1afc46aa0d84366a239e4bbe1ffc143a03be217a0777c3ff80bd20bd60f99040145b52365d1b368d7e06c301af81b6e11a544c7225bc0970499e0d841c0627fa1c3a208c37fe16d48639430704f44637c27bc0a1814860db20d8724910fff42d484958517214a42128403e08e45056282e28ba0de490b326070beb0284899e851723168144c09eb429521418270c3ffd16cc85a927f9063946ffa1c0521028d7e0361038680e240c6e4637a18a082c417789bcc1b0036642ddd177613060d841c221ffe8b6749150b6684ad84ee8200223d9088c0444040ba33190ccc8cc70667019c00cf40452421d0481855fa4aec379414d808cc15e216d48c6e49ea0c6f833286b882b4848a50a948a7e232910b10c1305a415df05690c130a2e45b522e1912bc099a4267214880c024f12186c0c56170d06c01b4f0401470d2387d1afc06c4035f036780d9c108925f70401447ba22b8115e11e20c728c0e45f581911189e32de1c1c870846bf01b080e20070e218f0d9e4369235f80d880e1a0713913b85b522a590a948540053f84650170c8b9a0c150ad6094a9355871390c785b522a590a948a6b256b0d9e490b235f88e8c4b205874119823d211e20c14860945f39047847ba18e50b3005990b0b0a2e426e026ec137c0a4f029401c8011ee863949c0a16600b34048402b4843a414f613564379235f80d9206f90226056083c0137a830e0233818de89da470da1b00374c4d009b142eec5bbc30ec64f41571156e85d414f50400435223539198e066806630339808a08451421c810b840bc29fc0c3c2e1a11ec8516431c227e813f61486080288f742b484d5921d206f2437a235f81b0c06be06cf0366c894415a495c42b5816d48a9642a5214d095ac3ffd159c1f520c888c3a02d00c9e85b5218e517ce0bea05c32191116ae4aa60b5212060b44327a128c25fe0882247e080288f744570116009040b6a47ffa11e90d988d9b436721b001b0c06c406fb837f80de80e1f089703abd162e074c49910479514d60b86453f815a42a5415a4260e2daa15ac49d20c728569098c04650230011710637a421420b2181a14fc054a437a236181b36474219cc86681a9d040046b7a1ae5198e0cce03380199808a08452422212f1854b2152914d6053e170d0401437921bd11afc0d86035f036781b3611d5241f0400433ca19e9198e0cce03380199808a2842e042f8817856f0a668911847d4080291fd241f0d260a430a7b151d0b9f170d0400447b21a910d4c8d4e4663833380cd00cc6033c833bc19cc08ea4475a12480902845a0245124388448475484fc2da925644a8e0e20070820530ffe0357035ac177e18ca1bee0dfe23cb098e42548b8685db0b86847b218e125303ffe16d4856042b122edc208a0b86429a0aaf836d21b00370435f837cc15a425180a7b0a9511a5492b098e853f8b8682e405f1821d045286f3a37a90d8406c4038401b708d8417c00c24192a25021c220c580bf7196f05040c95040042da2296856d42c6c152c8401458d928e853508268200a2da90ab08556441d02e7892941670167448120cd433da0de48de746bf01b080e20070825010a9648ec814d841341bc91bce8d7e036101c400e10410208d8205e0d84379e145c89bb026f0ee783610db6830524114304c29ec2a442da9234a898e4939a49ac0bb2054845cf0b86858d8299c54b41005234a898e493581521158c883e021488268200a2da90a7c0a7e05c32255c413414590c708fff465d032ec31e423dd0db28db746bf036181b3c0d9b08448122111be11e608028b6a4254812a0170c84b9104d0fff433823399198e066806b783538247a2d9e080291a544c7225bc0954209a102e8847113f0eef42f487ce83ac217a8763423d90c708fff42d4816a009028b3e0c7906be4360a361d1afc06c20362038380e240e06208105e402f00b868800082682d4120982b4904085b3a2d9911ec8451490e8452835f21b051afc06c2070d01c48863c249c123412060e0291cf436101b40844c3868637410051b3c86d046bf01b081b2e06c1023d21198413435f86cf43ffd169e0b4e047b218e11ffe859e059d812050c788cf6433506ba828b224d87ffc2cec31e447d408f291d542370367920d40d7e070d10c786cba1b391afc06c403880387c863c100516d491a54216012e42190152615ac053602a4a16080c728fff45ad90ad851722da909bc11a544c72182512ae46ae191c06510c790b6a42a522a590a82432211ee8479423d211b8831c365c08e211e6080288f746ffa1c051c0c8d7e036101b101b2e06d006c3811e508f4846402330122108dc209a16d486d9070711b08200a37fd1c0c8d7e03620365c0db20d87023d226391076209a0c14860948d2a2639173605d9170d040146cb81b6408f28856051721378263419182f8c35f80d840d97037901b400a949089042b847982a522a590c12860a42ec02e685c3410051c1c870846bf01b080d7c0d9e06cd0379c8bac10051bfe87014703235f80d8406c406cb81bc80da00d8722eb0401438821c491c4e8d7e036101b101b2e06f2036081b48152c88264844916786bf0e0e8200a38691c3c8e1f46bf036180d8806be037a01b3881ec107823d410051b340de7023ca215c2a5438390e108d7e0361037fc0e20070e210b0b3a02ce012050b5418f211ec851647ffa126409341206166e114845b3a1a950cca069e06af815c1184c17c61ffe8b3705b3a2a7d20901a96198e35be0c148abb02af05868200a23dd08ca08c721310b6a486706398200a23dd0e2087124713a35f80d8406c406cb81b040da444a216d48c6f4637218a00c541125170d0479423d2422c41342da90c7285ce030c019110e208d7e06cb81bc808f285840a930b6a431ca3ffd0b1010bb0870843d80f748b1703e323db921ca05690637a31b921d20628031504400170c85ce030c02a590c8886f246bf07108200a37fd0e028e0646bf01b080d880d9703680361c85143db90802856908748427d1b2e8d9b46bf036180d7c06f40413214d854b411c40a800479481d054a870fa42a90d88047120710a2e4527842251b3c86d04369235f80d8406c4070701c041c4e42f61bfe870146bf01b081c340712210910c016d50c6f4637218a00c540644430c0b8685358b8685b5218e518de8c6e430c830d820a6191218de8c6e461b106c8820215a47b7428b91ffe866202948403d0f8c8b17084a07ba86bf03678844c2da918de8c6e461b105b82bc215e91934169208028e1a470fa35f80d8806be06cf01b38211c209a0a42850e09030401447ba11e508f488df02320119809108826436821b08360c1c4120d48d7e046f8365c23cc1450295423dd08f2847a44630237c244423dd145c8937024e0488883106398637a31b90c3241b60c728dff4380a35f80d840e0e070d01c48181c8c6f463721864830418e51c1c870846bf01b081bfe07100387105a8314064483150b8685f38b86847ba1c411c4e8d7e03620365c0da4414a08c8122218dc905f0657864485b5231bd18dc861805d78b868637a415c0c98191216d48c6f463721730189e2e1a0910846408f5063847ffa34fc1ade0afb45a7063c82c8054a82d604988332869a82fe0b8686bf0d9785b5218e517ce0bea20470b4f0903060a481b8609846f04888413211e9083c2a5a1b368d860de906ce08f305fc05b5218e5170c8be605fd864485fd82fa832242fe85c34145909b0408616d485e502f08b8685b5218e50c14860942fa02fac170c8bf70c8905164286012c4268c100111ec8ffe03d881f041f76404e08028b6a4254012a4801c1b107034205d090286664667067a8517218e5197e06610c89040145b522639098c84a80254812d812dc0b864413238190d88361e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16721 20816 == neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16721 20816 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 7 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 8 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 4 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = false) (b68 : f 68 = false) (b76 : f 76 = true) (b92 : f 92 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 72, 136, 153, 184, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b92 b103 b107
