import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (.fork (leaf 114909770817677) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301511))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945329673))) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 6107127827))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005338427527))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 129204361732267))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783081) (leaf 106114751766697))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (leaf 132504104607913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92484965266054652776169490) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 64325524299813))))) (.fork (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55530505183301) (leaf 42336097181701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (leaf 51132727140421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 59928820162573))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 130305886822541) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 53331750395977))) (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 132505178579089)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785941) (leaf 121510599237829)))))) (.fork (.fork (.fork (.fork (leaf 134705007239381) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317907527))) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653084887) (.fork (leaf 135804250415255) (leaf 118211661586583)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 53332690018385))) (.fork (.fork (leaf 53332690018337) (leaf 70925010280529)) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 110621361578709332567834702))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519461942))) (.fork (leaf 113039213253971785714155574) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69827243663455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4325653)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4309317))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4522389) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4538779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4555173) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4522429))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4506053))) (.fork (.fork (leaf 4538821) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 876563) (leaf 1925139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 12550766636))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 117659421818926))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 117659958689846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (leaf 1925187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))))) (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (.fork (leaf 15772319828) (leaf 131955623329876)) (.fork (leaf 14228021332) (leaf 16309190740))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16108052592))) (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320))) (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 5866057) (.fork (leaf 48861127243) (leaf 49666531917))) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6505233) (leaf 6431319))) (.fork (.fork (leaf 6587163) (leaf 6595163)) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff03ffdb7b4dfe942c103eb8c1408e26039903ae81ebc0f6247b317f987ab57fec2cd6e063304b982611c1e0e2a03926056b0476094873181e981ecf815ac11660874385039481d7a0edbc06305fc074383e1f024438fc1cfe0f7f07eee03187ffb6f69186c5d782ff4a16081f5c606e303c981211cd407ba4b25b72dc3db43ffdb7b4dd782ff4a1608160e0fae03a203ef91d54dcb71f350fff6ded230d8baf05fe942c103eb81114073a5d9e372dc39b43ffdb7b4dd782ff4a16081f5c0bc7039001d001da60fdc07ddb73187cb43ffdb7b4dfe942c1181211c840e2e47ffb6f69186c5fe9457f82c1c0ad942761ffedbda6ff4a16081f5c603e438903aec0f5c07b4be4f0fff6ded375e0bfd2858207d7180c51c1c070a071f8391c0e34dcc60e2d0fae301521ca81d9c076a03b7178ab00143ffdb7b4dfe9458383eb8c040601d43f503aadbc557a7a1f5c0e7c2f15600a87d718068bc5580461ffedbda6ebc17fa50b040fae03f301f71b98c3e4e1ffedbda6ff4a2c1c1f5c5e9e0753e00287ff03ffdb7b4dfe94583839f00e84de4a1c9f0fff6ded37fa50b040b072f4f9769c3a843ff81ffedbda461b175e0bfd285820499838581ca6075c03b303b481dac8eda076325945b96e3afa1d860f7207a9dfe4aebc173187a7c59ad1f5c0faf0525a2d1d0c448fff6ded23248bef285fc05fd031381c8c0724074301d101db60f6707ee8169816a40624062583ef9be800f9a6fd783aa9125605062f89069351a748d3b469e234f919360c9e03280329819340d1b069b034681a440cbf1ff109c544f323aeb05a126ba02cd4292d0a4c8fff6ded23248bf0a1a4d4d96034e91a768d3d464d8327819460c9a0330019f01a0411c62f8903e9909c00a4b429336f69baf05f8744b782ebc7ee40932056b8e940b4d02e08455937d1415068f0e426e1e4eaebc161803be4292d0a4cdbda461b175e013fe0a0b0281014100ef88f476fbc079a83eb5f7784dfd95cafb117d98bed6074c075581d411c9e0ea7038403938bb4ede2abd7f07aa2faea391c1d0e5e2abd3f0472447d83928beba384a14968fff6ded224ac0a0d7d0a1496852647ffb6f6919245f49452d8282cb5a65f50470783869137f6b56baf007622fa5238381c7e5aca1c5f0e72bd3f5f424719839c81c6578aab7b48c362ebc5aa98739038caf9fd75e2e62d7ac00ec4166b462323eb8be6e863208d95ea38525a3ffdb7b48c922f91225bcbe52df122f5b979a109b40e332d6421eaaf4f438ccbe4cded30f515e9f2f8601d411c9f769e0a4cdf152f8c226fc1c665d782f51a39981eaedc160f515d780775a386af8257b010a4c89bfbe1b0a4b47ffb6f6919240abeb56d07aabd475eca47ff175e0be040ef74779838681dec0e572e628eef8525a3ff81ffedbda464916900bdb8072203a103d8c1fa40fdb2f708292d0a4c8ffe07ffb6f6919245ee5426d026f00f0cdee96cabc46a8525a3ffdb7b48c9275850a4b47ffb6f6919256aca14968fff6ded230d819257b6e1f5d7b6a157d5296bd9a5ed308d90292d1ffedbda46495ac68293375e01ccc07b007aba1382e0bc11c911f63dd6b7bd0a4b47ffb6f69186c0c922d4483ff8bd7c0ef74775a3b9c2365793e14968fff6ded23248bd6e07a826445ac68525a3ffdb7b48c922d582216815a4e6ae14968c4647ff03ffdb7b48c92062f818c018c40e4a074503f8923656aca14968fff6ded2324ad5dc1d88bc9407da03ec0292d0a4c8fff6ded230d819245d782f37979fcbd1e853604dfdcb48525a3ffdb7b48c360649175e0bd085e796a5403e7db98c3e3a14968fff6ded232480b056ac61ffedbda44b7979e5154c058296f70a4b47ffb6f69186c0c922f3896368b5123e3abaf05cc61f555d78055f179a9b98c0ad6b84b052642705e638525a3ffdb7b48c9202c15aba8525a3ffdb7b48c922f29225bc14165e5a42c15abc8525a3ffdb7b48c922ebc16b1915fe0b02b87f5d782f2796af4775c292d1ffedbda46490160ad634200908e4888f022403a081d140e764525a14991ffedbda46490138012645e3907372160ad5dc292d1ffedbda4649175e00ad80b132d5ba5b9916040d76693423538b2228ddf20d50a4b47ffa249c12560a52052b8296c14bc11c643302330919868cc6464d832780ca00ca60667819a819fc0d3a06778352c193e0d260351039cc1f54852642d2231191ffedbda6ebc1772d0b680b6b02f302f38179e0b5e0753af764bbc0896f2de483e5d1626056c2ef7a2c080fc4ddf04537814d00a1405fa5349d0b4aebc5dd28525a14991ffedbda4649175e0997e4c8103f123cc90a143d7c2551112609557773a1496852647ffb6f6919245d78077b2285cbb980f9742c11366c0fc48586224c120d095562e961ef0059e263a575e27aec1f68b7b4dda46de48767cbb4e87620525a14991ffedbda461b03248baf05cc52644176c115fe0b022c6d22cf01f24ddb1428406b3db8263cf6baf1286a14968fff6ded23248baf04cbf24000e94898fe3e4abaf00e8f2e5f874e9fae83a7d10048a4b4293216911ffedbda46491763d0938093a0757b656c142e0eca45811366c1d7e8b1302b6524eaebc17068baf40a4b47ffb6f69186c0c922ebc16368bb0207764775b3d5e908c292d1ffedbda461b03248baf054a8b0ef0abe2d66220091496852642d223ff81ffedbda4649014e814f40a7b053e02dbc0e280e2b039a039ac1d780f4b07a703df01efa07c007c101f090f880f8a040b016c01eecdd4544958296c893c8e9b43302330d198c84e0064d81940194c0d3a069301a88ba8c0f6e42c11366ca8fc1ef2162773ee0a4c84e00525a3ffdb7b48c922e9e03db90b056b1e14968fff6ded23248ba665d34074da2c1ed5a42c4ee97c292db7b48a0b2d550eea8525a14991ffedbda4649015b012645ab3455b22c080dc08dc246e1a1b890f788d4e03540354c1aac54656cb5035f01b0c06cc035b035e8174c0eea4443b3e08a496cf840793a254c0a680f3c6e83a6744ba0a84dc0f015bda6c0187b882392292d33a212e303c0223f9127a0a27043f1279c78b4292d0a4c892705290295c14b60a5e224f2198119848cc34663215b019360c9e032803298156c866a069d033bc1a960d26035101b811b8686e246a70354c1aac0d7c0701835e820324f820793b73441dd48bc3050b8417cb58b687a14968fff6ded2324899029d9f058102cf00f78cf842e098f3c87a982d1db97e8b57071f039f82365706ab9760e320739046cae0cc14991c26072802705c40846782c4c236572ce9ebe1dda168edcae45ab838f81cfd706a14968fff6e312249c0928092a05290295c14b60a5e03eb038c8080088e345a3b72450934093703940201811dc856c033036a6419360eb34659833a81136274e080088e3429337069101c088b0223022381d0c056c2c210e940b5320e6f4397371f01cac8bc3050b8e9ecaabefd5a12de5c792d490e7787ffb6f6916045c6b0e5f8a69d7aaa0bf7421901cb10bd05c224844363b8ecfc292d0a4c8fff6ded23248174c5c2365da8142072fc1f581ce404004525a3ffdb7b48c922e22225bcb8a05c19440781db00ad85ab36c2102c08b5241d9208008a4b47ffb6f691924080b0723015b0b566d842058116a4871bd71010e188bc302b65ab98761dc198525a14991ffedbda461b03248b85407c8438b03e49b1b4cc88056b824c874a02e08650d26b3d952cdbda461b5aa982b61709523645c186c210e2f829336b2c7cfc4a688354292d1ffedbda464916135127a0d3b4bae58e287d783dc80fac0fb32e0922b580f55610aac0342820ad85bfe2e050292d1ffedbda464901eaad5a4292d1ffedbda461b0324815fe0b022c14163811ea407d06c3e5a938525a3ffdb7b48c3606490249c12560a5b08e336fb515fe0b022c14163811ea407d06d4cca178525a3ffdb7b48c922df1332fc990254aa074f23d48b55a3caa1d3e8eee45e181eaad5cc292d1ffedbda46495abc8525a3ffda9720ffe2de5210b81c1c070a0389038ec1c7e0e43472381c690e10c4b71c975bc62cd70fff62bca2cfad8fd6c5d154c0fb64293219301f5c07620525a14990b488c4647ffb1181124e049404950296c14bc5ba72dc5216d817fc0bff0631039281d140eab47dfa28680b1413a70c41052642d222da8178e0e7f074103b481ebc0f7f03f303f741f788ea75303a471914340ad203302330d193606500667819a819fc0c9f069316c7c1dec8bc25eb70472429323119b6fc85100511039981e9c0f5743a621380143508aeb6e05b722dbb16db50e4007c007ddb0260753438981e960f56604c0e97839901d02db6c22281c1e0734813505266daca14e81cd60f76474db12790b140a1a0270019811986c6f9464d819401784066a064f83498895a3baa0a4cdb2c6d9f22868b6880526427011be55d148ddf46a7035d8b68c5b49234d90262da143ffd0b0054d88ba908025ce08472857f816280f740ec603ee03efad66c14991ffe8750475503a681d1c0ea3027016b35238c85802125219811986c566464d81940955cebee7cfe3f5d074fb6c89293c2e8a4a50a2f080b140e1a253546f942c5039d9cdcc1001168ebf72224e07678893204bc5d83097a829323119b5ce5b05463303df41f9e0fd707dd21d490f948fda4589819300bc00a1a220d215b162cc3ed90a4c864c2d6d16b70b5f8daf84589016283a743efc1eec07505ec007c8829321691b5e085b6074503e6d1d5685e03be15aec42f016ba01d370bce0e9c8e2e07b7039ba04c56b5c293414991d760ecf03b501db81dbe8ec75f0683afd1d1e8b13b5b10f4e03da5ad29303a15b07cbc1780143411b28df30e2a03925abc855f588e829323dad0f50864c02f042f4a34a88e3ac3b8eee8270584282933632438641d32d5e43d381ee56af208e48ab646e1a1b891aa60d56035b035ea214c39cec3043eb81c676ad2b2af64ea0a4c8a1799a30f53b5690fff4569d5fd83ec039cc1c645aaf2cd73fdab1895aac03b14ada8589da99861b03b0ed48c2f0eb14c21cc358e05a445ef96a850bf4854602e6194a8439811111ad48d6b46a701aa01b8e0dcab0890526428513e097af857d60a20a91783e833dfeb005684c1ee607622d4622b5ed07d6a14b5125a7e4f450fff455f15bfd15a7581eb5028abe2c4716918777569f81df458420eed0a4b450596919b4965a7843ed584283ed03ff8b272d90c45d31699db2d05a6802b521a191a1c8c9b03280348c1a7e4803905b3f727fb105266d28aff617ee48c9a464fa1949193606500653034e81a840d27061da30f176cc0faa474fa3cad1f568932254c524a87ff01d391f24856a6c9225c5868741d880fb459396c210ff687c7c1499b47e8932074fa3e79aa8accbfb4510a4b429323ffd1f3c876203ed15515adfe8ad3265f968a01d3eccf66aa9814200a140782479f23cad09b80a27049e922ca523568813b3e8d234693a326c194c0cbb032946d8acb40513ddbc42c4c156c8dc246e1a1b890d500d5306ab01ac00d6c0d7a8cc5096f2cb61683c1ee7683615a456ff3c27080247cf23ea90ec407da2c4715161a95056ff4575156441d3e99046666165d839d654982aaf81e09b3ca59e3437c237c91be68df646a701aa01aa606ac0353036f41b0c06c806b78761812fe84444443a1068b2f812aa0a4c8a72a89f080242392292d0a4c85a44623366881e56d87619b29642c1e349ce2091629b5517ec89b625502353817c40d8f436421b581b7a0e0303540354c1b440deb035b01b6861b604444443a21dcb2f805b86589a2e2c173c05f2031a031dc156e8a734b24028e812440822443b22929107808ff04f3897f4b350860e0d7a2326e4164188918a686a0464f0334c12bf657e14968a272ccc3623420328f3e6c79030881e34bc254ea30a4b4293231192458a6d545fb235382e4e0dbd070183c69136c597746c7a1b210d500d5306f581ad80db408876cbe12c4d0c680c771dfc829cd1474a8aa100485a442d701510a8582ade243816920a4c8a13050783cad1e7c8c221e128ede132462577759f076207b9d96985e1d46583ed5860864d2327d0ca48c9b0328032981a740d420693cd9287ff019c80d30832ab21561460a4c8586050b942104bdc238d14968b47431123ffd1934864e464fa194919360c9e03280329819e60d1f0699034e80d1c0d4206938767c4fb40c3c461da2d6d76fc3b66060d88bd46054fdc91aad6489b2240a4b429321691b0840f8f477736170b18c46a71fb908d551d3e84dc04db88d909dd28782478d214d2c24c233c9001320e1ee6080242393645510c40863047d823f01c1e58d0456b8aa2d4d18763e1ce607aa07d7590f84b7d8c7856b05b39cdf41f581ee458626c2f0526aa5390198401211c90a4c8fff42ce02f0c4dbe8ddf46f121bc91a9c0d530356035d81b1c0db206eb035f81c0c0d5708a58f52920324ef7b1db0e066c4aa354c1bc49b7e324a337e162e88c612bfa114811440822447f225981486097b44ed0a738525a1410b1c43ffd160e0b020b2585ccd1d4d5fca1ffe8582058101ed81f26071607a783e581d7c55451f1d042e070b038981c540e3c03901632038c426fec30560a2b7fc3ebac61c292d0a0c0aa6b0bb0f722c4da2bfc1f5e58b92c5d92b69186cc3320a4c8a17b0970fff45e1962c1ae5c8c360581059450ec8d87c1d8d0a4b47ffb2b69186c0c92058382c089416b9e842932285c74f6589d2c4f93ce01f3ed87c0fa10fc76ac78fbe856b0f552380c292d1ffed87507d995524b0fd2b6a1c068e0646a70354c1b1c0d5206f1448584ffd83b8401216912032d42913682380d34ea9046055ba35380b88041a0361036389c4e12aa186c0ec3b0f50526450bd84087d7961dd157d5afab0c03e7a9ed152ce14968b47431123ffd154c58602c3422d680c4c554847d3230d81925569a14968fff47d79552495b48c36076195bfc7cf4149971a63a475c114469464d2327d0ca48c9b0328032981a3e0d3a06a10349c4e17613a314c570142c33a8ba38d0c3c861db20a861e5282c88c1545e17be08730ce8a9a6d17ccebc617be087335ad3a4e5da44a4585e185b40253450034b3c4c768525b60e10a0d52d6afa48aff03b103ff8b04e581a450d81c481cc6075c03d301eb81ec68f672c14111807b5d60707ffc3ff81ffe842e0707838581c4c0e2a071e01c890e484874461b02c0a86cc59ad14968fff6bf6230d814160504028102c080b04575a2bf935ff8b0148b1a07be57f8ac0195fe11c760e7b03b303d6c1fad55160e280734075e03d2c0f89551611140e0e072981cc81cf80744aa8b4dd8471f839fc1da40f5e03f357be8b27059442e623b3c074b83aaaaa2c14991ffed54a2b9715e00901c484d24599552088c00e8b03ab23e2c0f8c074607ed15f650b0004e0afb157d7aa71487e0f9d55421f9505265f19a41a97691564e1ce407d607ffb5ea915a657b8461b038cc0ec407aa07d703d4c1d8657c32bde8e9f82d222da81c7e0e8207bf83f76a41c39cc1f660f7307b9038ca79c459ad95b48526475d83b3c0ed4076e076fa3afd1d1ebe0d058b0178009c11be610048a4b42d235ce0aee655b32bc7228181404166b656d212701274093b039503aec1d9e076a03b7010301dbe8ebf4747af8340eb48eb7458b01781f25c59ad0a4cd77f2426922cc9042c4602a5c01d590f8c074607ed03dac90eafd861ffd56da1d760ecf03b501db81dbe8ebf4747a3abd7c1a0bc2058b026fe37cc292d186c0a0b0282014081d86052647ff15d24aeb456ff42fe01c900e880edb07b381f101fac0fdd03f821df11f348fbe475535d283cd414991ffc053a0715039a81d7a07a607bd83dfc1f068f8703db23a690ee88f2643dd226feb80414991ffc0a1b071301cc81d740f4b07ad83d781ec48f66077323c8d0f388f4f474ba26feb814292d154c57344505d72a87ff15cb8abfa8ebd07c1b11807c5c3ff812660ed662300ede8525a14991ffc0c36028201408ae2855fd4499838581ca6075c075e01d981da40ed6476d03a391d5c8ec64759b5c1075b414991ffc053a0715039a81d7a07a607bd83dfc1f068f87074d21ee90ee88f3b4793226fc24233bde178738caab5a8bc39c6908024525a14990b488ffe2afe95b510938093a03850385c1ca4072a075d83b3c1dae8ebf6b04063842f9030e71db4152a9301e8eaf468fa26fc17860c9b033003b1dadbc8506ac1505264747a285c737a8b1306c7235381af8114b02b6468f87ff15af81c860722074181d081ec607c207e91582031c217c818738eda0a954980f6a5183bdd1a3ed4a8064d9596c3aa438cc1496852642d223119ac0c896f04df839c8ad4885b60318031881c8e0e8a0c7085f2061ce3b682a552603da9500d1f4755a326c0a0d596e100484724525a1499acda841004478112011f40e0e07410205c08f40e6e4c7085f2061ce3b682a552603d17860d1f464d81980acfa89ff0283014100a040e4f472f21cc14e448d7646bd235381aac0ddf06c94c998293358281cec8e4f458985b992d20856c0499035d90d78899b06a70354c0d6406b6277905a446233596916d40c630319038fca95054830c7085f2061ce3b682a552603d1d4e8d1f464d81982b05420090b48d61b453d029ec0e280f4e07be820580b600f6e4c7085f2061ce3b682a552603d17860d1f464d819800a4c8f766b14958281d368a170589815710ad809320370237091b8686e246e3235380d500d5306ab01ab01c060d8606bd0364c20324f8204bfa417c2554292d0a0c0504074da3c9d1626055c437021b891a9c0d5606be035e822973e0a1f5c07aa2b0b838caaa2c292d9010180d2b04951401c6430e71db40603d1a3e8c9b033003a7d78c0ebc21c6552a29eb352aa903e3bae1c645602473913d64777439caaa2c184241fc149912644f8293810aa607190292dab6ed5c32ae22282c175e0f5302002292d168e862247ffb571d17f40bfd062703a180b4c0b520d26a6cb01a748d3b469e234f51a7c8c9b064f0194019460ca6064d019680cd00ceb069103408197e3f7205a32690c156485584593029fc0810889b04230835912ee8a56026e1de6a406239e8aab077baab7757021d740ece076dc80b87ff01fc01d060f6203f44810aaa51552088c00f6a903f55afa96b0eba07b1311807b5420091ffc040e243a0722861b039caad3414999deece6345390299814d417da4dbf55a1475d03b381db65591a9550ffe2acb81fc00e44074207b103d8c0f8407e807e954a1aac823ecc0fac0f53ab230a66053517daa90a4f5787d9d588aabf05a582cf0097e44bfaea2c890ae6e20b488c466abe22da818c60632072103a081ebc07e6a91305862a8aaf5f9fae955e41ee755da1c940f6603f5548caab5152a916340e3c073e01eb81f84bfdf47792233caa8e85860fb908e3423b0286c1c4c073207ad83b990f58d55b074bac489cc04a5b8890e8d8e4af73fea84679551d0b0c3d5a1a3e8c9b064d0348c7ee460761ffed4aa458113d65903e8ad22239841a87aaa3eaa88c01fb219252b6a88c01fca0a4c8a1798ff0a4b47ffa324aa554292d1ffe88cf263fa2bfc161e07ce640fa2b4c14b735fa0a4c8ffe2a5d954991d760ecf03b503b5d0edc0eca476faf8341d5e8e8f45e1026fc7cfe05888df30ffe2a8c83f880e440f6303e103f481fb60fe347e321d517cfe058898ff54d72a8a4ada97d821f8125349b7e08e4852646232249c7eba55004288028881c4e0f4e03d801ed01ed6874c47ad23b9d7cfe064c05e101621fe2c1499a9f08f8207c501f190f78be7f032654d8829321691a9d685b4072101f891d4e8ef647efa285c0b1016041ef04c7387db214997cfe064c2a7203be8a9b01de20b488c4645e11536517fc0bff072501f911d568c3f42c4160487d5b159a2bfc11c90a4c8c46458f8164018cc0e3d07be83f3c1fae08f3047b8315c0c5c0fda47e1a1d491de6850c223022f080c98058804df8249c7c6e441f20fa8fba8525a3ffd125752d60a4cc46004df8efb83b112b68b35d401d1b1c86c846a70354c0d4c0e0306f98ed0c860c30d8a1b35296a47c149a1c0c915176870e332a46166b84ff93d7ddaa414991ffc0fff43e622b4ca4145214077bb48f83aa420090dc08dc346e3235381aa606ac0353035f00d6c0d930ce018d48293213800fb151fe0a4c8f97640f948501decd23e1d4f0a4b44ff814189ebe3a9e1ee751620a4c85862a3aa2e984e161d9f07b723ba9142e5aaa18768c3c6a35a306890240dcf479e23538118c0dd315f90c3b461e2ed9818060f2744538ae6855302add161406e046e12370d1a9c06a806a98380c0dd00df3080cd081a926215b0a544533c03b115054a828d44d1f5505061d3f19c04946122c83ed03eb81ddc8e732a15a20091bbe86f046f121bc91a9c06a806a981ab01ad406e0037c036f81afc0d572a1aa3d69153e0b0a230f080242d2350a433800bf65e862221d173c0b0a0425855283d515069100485264533829ac14de0a72080ca9b41335a0e064d3aa221d1aa6041a042592a587d5a2c287a0e1cbf0833ba1e85e18eee87d7039cca7a687da077721ea8a7ee880242932377d0de49ceb6239835380d580a6e05378284c1ad406c206c701b800df00d5705fba221d08888ab7441b39eca9f9235380dc00aba45850fab8353035f01b140e030ce004064a7d413111f57052645098283ca7ae53d846e12370d1b8c86a806a981ab01b0c06b606f98364c7a7a08875cf60bf7897c8fab840122048151453b0156f07da077734d491a9c06a606be036281bbe0e030401214990b48d37c4537029bc141e0a1303d514e91102453b0055ba2a2c106c083a02dc211110d6c8d6f46a981ab00d900df604bea2e7c5fb420090b488dc346e32354c0d5806b606f98364c088890c11cf70bf6840122089a7260ab746e12370d1b8c86a806a981ab01b0c06b606f98364c7a7a08875cf626d882d234e140b708a93425a01b711b7886a80356035ac1b1e06c41e9e812a84bec16910b880b83136c29b741be6888746a981b21370c1ea8100499c0080c94dada6e20ab7441b020e80888b35612ff0dc346e32354c0d580df306c99255840122089a6be0ab746e1a37191aa606ac035b0364c110e884a242705a469ac82a4d0b7086dc4aa73a53840121691170605c4136e89bad1094221e100485a446b5036380dc006f8055bb4d1c12fe883a02e2533e8401214990b488a6e05378111117ee883605c1836dc0dc10ab61496896f050581d881ce607da07d714b401f5487aa029323ead161453284539029b83380c71946bf251a083543a7da6480f2b698c0faa9db22513d19348c9f43292326c0ca00ca6069d035081a4e1d9fa3ff0526697c0a3e8534e9cbf1e838e79d086439e6080c81b811b84c7ee45fba35380d5005340507036780d600d8606d101ba01bd639dc44e38c36c1514054404a9021d9115413ca174c106a45db0ed201bbe86f046f1311cca5aa0d4e03540354c0f04c83306d9037a80df00d8b06d301ba81bde070606bf038187cd80f3e53448710d289e8c9a464fa326c0ca00d3a06a14ca88525a26dc09b8078267b50f1a8525a14991ffe89270495847190e980ea24661a331999020650065301d410e948d2614ec320b50d440b0a240903a59141c52b6480caed25e83d1c5520d48bb606efa1bc11bc4c47306a701aa01aa60db206f501be01b160da60375037bc0e0c0d7e07033e6c82932233c1264525d44ff829bc0a640a170285014200ec4526803ed03ead161e0fae2942b4a11238c8cc3466321940194c0d2614ec320b50d4439ba24090f228773d095a86aa11c914968c4645118144811e408f60316031780f248f3a47abb3dfc9f780f1344db8255c9ee429f0477fb49ad174c1d9f67b9c294934489e5d139e12ea1004847244478112008f808fa07450204c08f0073c4587d08d8401211c9a4a2881f04478112008f808fa07450204c08f0508c11b70fae03b101eaa7afc25bc17871a3e0ec549260b0d11760b0d3e0a0a4c8c46691ea18c018c40e8a07cdb32d5994cd2140755a285e7afc11c914968526462323ffda42c8b1e02c8039f40f948fc3456994828a4280ef343a9224c8142e522942815226a9122471999640f4269070fba8be4063841f74a70b02c3030f1a36e0c0307a13278c1e5e88a727c1250ac2b9548451f1e8fff45699437665ad47f515a407aaa41b0586a36f0e9f6904039ce7afc292d141735fa0a4c89ff050b814201f1ecd7e03b93477d9964471a1876bb66187951b428eb1207c1d3ed1df289f8200908e485a468ef93d7d111e044804498204c08f00e575391a35d91aee86bc46a701aa01aa60e76436e04c351be60a9245c1a6d8829323ffd13fe0a170285128391dd68ee34569ca1482392292d0a4c8c4647ffa144014460e6603d421d311eb48ad3221d024c82f9018e10773a9c2c1eae8a1702c3146dc1e748502250a030f10f248c03045393e0936c2278a9f08952e136f947682392292d188c8fff44938294814ae0a5b052f047190cc08cc24661a326c193c0650066f834e819a60672064f83498a30c8a220511839980f50874c47ad22b4c9afc4cb21385928381dce8f3a539b830ed118c0792460d027ed1eaeb9a742c3054b936fc10010a4c8fff47c7a2b4c996acd7e265909c2ca278a737061e2300ca2800e4f03a423a590e9487504507143d94dbe8bb705de8377d1bc486f246a70354c0d580d5f06b5036380da00dea037c035f81c0c0d570443a11112032087702190f2481d24d14c4411822ac1296040844f3225ed107e0a3304b1071217c683a4e10048822443b220f010fa19025d1d03a4d127804d244c722f89ea3d28389ebe873c42c30e768401211c91ffe8ad326bf132c84e162737061da30f118340c032890b28389ebe844804490224c102e0e57439e309810e608d7664122353812cf27ce1004852647ffa16701c9e0748474b21d290ea08a0e287b29b7d177a0ddf46f121bc91a9c0d5303560357c1ad406d006db8373c1bb40d7e06ab8221d0888bc92287da20d81156094b021b015d113cc8a33165d0472443b22a48121e090b0ae94e274e75836390d908d4e06a981a981c0606b606f98ed0c110e844445fba2fd920ce10c1043b810c80bd00be2074923a4d131cba5709a50a4b47ffa24ac61ceff8a1ffe8aff02c102c1e867c14999ebe850a07d523ead0fb527020a4c85a4462323ff8a10a8b6a05b581798179c0bcf0631818c81c840e8207eda2d781d4e87e247cba3ef19ebe85360537029bc0a680a170285015b00bf486f846f9237cd1bec8d4e03540354c0d5806a606be0356c0d600d8603740ecac0d780dc306b7c9ad85a3a1889a11f20de1004840e040f039281c2493ad471b33f59f1f414999e708a17028501de1942e3bbe180e0c06916d16e646bba1af1911406a806a981ac00d6cf61e0ec5420a750488a325af0f73a0ff3c8d4b8a8bf7829323ff8a0da0fe2039101d081ec60fd207e321d519ebe89ff029b029b8142e050a077bb27b8799ce7a123640802423923119a05a8b1e058f816401c7a0e7d07eb818b80f948fba47e1b4135176c106a46efa1bc10de48d4e035401ab01b9e06ea06fe0355c27820822454f9afb8293340d114dc0a6f02b60f430100485a44e5f84da117ee8bf64370237091a9c06a803530374c0dd013c116db020890b708a9f02e7057c8293308341264056c27bf907e9737e4da20a4ccfe2450b94085a04c8e6e68120e76a811a3e3d1787407a1eae0e369e710f5a09d681cf279c4200908e485a467faa112011260e8a2130235d91aee8d7a46a701aa01aac0dd306ef858051b2406e209b4215101566135f12fd05a444bfa25f9094c59e60a4ccffd45390738839d295ef262314b409b421b810dc48d4e06ab01a981af507ea0a4c893202b613fa89ebe94b403da04da151f406e04b83989d87250aa2d1ad486b646a70354c1bbe0dc326d10802423933f3c9f8c88620431839281c5c93ad471b215b008848d6a435b235381aa60ddf06e1841a89b44200908e4888f022403a281cdc873c473b33dfcb7341f680a4ccfbd03d403e490f90cf5f45370142a4f141eaa7bc420091ffe859c27d122ef020d48ddf437821bc91a9c06a80356035a81bb40d9b06d301ba81bbc0dfc06ab81111165c16e3041122a2810665cba1004852642d223ffd0b383d0c14d3aa3e8397e13684443a1b811b84887d06a701aa00d4c06e806ed837ac840a8822559182cb814de0a8a041982fdd0ae88b820be1052642844cb3829321428114e238a1aec8d7a46a7035581bbe06e208353c6a829333d7d13fe0a6e02854f6e963a06728525a289c127a48b293cf0fab64e003bbd93e01e5a88e6106a84f9080246efa1bc91a9c06ac06c70355c12fcbf5f12ff08cf03ec4f3885e1814991264056c40a10a4b4505ccff87ffa2b4c996acccb27a88c39e7a24292d14ae0a5b08e32198119868c9b0328034e81a8c0d26277e89c2c61dc292d731a980f4be4063849b2a8650068fa1a414e16052a02814f1c8525a3ff81ffecdb5452d814a814160504028113af1154c0ad302c1132d52f9030e70c708fd744e164efa07f113bf19996398d4c07a19401a3e8690465d01a201a2c0c9b064f01a081a140d47055e13bf4186e8ada02002238d168ecf02441f022f5122c040845772104808280a960563a2ddc5adc10010af08af249458108263bd34545a3c3ff8993c3f1a1ddccee327744ee9845393bc84dbe4e6342c34e21823921499188c8ddf46f1336411a9c0d53030518b0a64d8fab829321f911f7e893202c34a0985750e635300a06500344034580fb40f2b429323ffd0b380932079f3398d4dbe8ddf43792f5f11a9c06ac06bb037581aae0b17445382b6811b68400440122d1d116408c304112208c081084200555a2bc914fc716a9c328aea0b35afd741ddc8802429321691188cce8545ff0300816be05b2062b031681f3687a4479b22f0c1264056c0c4f13a451b1c8d8f4364236491a9c06a806a9835580d4c0d7c06d1037ac0d6c0d7a2200a221d08888a6b08521d7e93842484d12fe86a646a7a2588128e0d4e03540b6cc1bde05f417e704724293231191ffe859c272001e511e7ace63536fa377d1bc486f246a70354c0d580d7606d9037581afc0e0606ab8452c7a949019058ba229c11b6cd9042300182811fc8c67451918108401211c90a4c8fff42ce062989932947606c72363d0d908d9246a701aa01aa60d560353035f01b3c0e0306d101b680dd83b4308a58f529162e88a7046da1180118608fe4411228c81296ed860a4c8bc3271983c891264056c0c4f0e94031b81ce20a3b138a1d2542c4dfac43cf9314c4c994a3b036390d908d4e06a9835f01be6114b02b618d08401225f912fece1a44b30252c8014f5f09c348d8e46c9235381aac0d7a88d13f330b490ffe270503f881f8c87cc477ba3ccd1e8c88c60587859e05d2c16151da813211cd8c14999bfc87e447cda3be90f4888c605e182c3c137e16780b0aa7089fae937699bea0f9243ca332140f90ae960b5c3a8b85e1937981e5c8f3f4c531326528ec0d8e4364235381aa60d7c06f98452c90966342161e1678174b069ad12fccb0c48a5a35f91aa60d520eb50759c79141de199043bae1ffe8aff0581014991ffc4dc747f121f911f368efa43d223cd91f7e967804df82f0c2d2c4b1e9416bf5d26deb370898fe1de217863a7b263f83cb975163ede1ffc0fc647dea3bdd1e669678174b05a5a55043ff81ffeccb726d122bfc0b040b0207dba3f190fc80f9242933212c126404e0094d0510474a0106a271d0fff66be22b4c1f56cccb26caa47190cc08cc3464d819401a740d269b2717c80c7089c2c1876bb7e1879080242392377d1bc486f246a70354c0d580d760368035f81aae08db42300230c11fc882244a599028525b315a21d41f681f5684004471a18891ffeccfd2665933fc7eba0f8f669705f2031c2398d4c07a19401a3e8690467d01a201a2c0696064d8327815b4068206850351c9aa60c3b461d334149a26bbfc447302c98188e0c6a055e04bb0e46c2d1d0c448ffe07ffa1838183e3b7e0629a2d6d1878859214049341116e60b7605d305c48144c0acb4219134e81dee8eef43b82eaa23ec43ff89a680fbd43c323ccd1627331275500526449909b406c10335e67670a4b45a3a3ffd12540a5708e32198119848cc343312326c193c06500651833dc0d080d2b069d035180d14068806930341c15b44d13460f934105adc1001168e862247ff030ed1874cd0505d9a2e3c15dc8abc0945897f518d462c678c42d1e0c44860e1dbf0314d17a5112e997e11c699830ad2267b24719997e3f5d07ff133587d943ff81f648fff6673a1648164c0ac208d913359903eccd8083503ea98fca8b137aa9052642700149999ac896f23931207d99b0106a07d522c4c51f43d5423c4a24c8e6cc3ea916264a6a99a8cccc1ddd0f8f477723ea916261441094d072a9744c738a17863e3e1a7e86a2464d832981a3e0cc608e3180f84a38229c750425fe402c1d9f8f210cc3466321940194c0d2614ec320b50d44edfa15d407da99370fff4569cc968463047083302330d198c8c9b0328032981a740d26035109c2c1878c81218770a4b47ffa3be9903e842a0216012501254413e1ffc0fbd42c34c7fa63fa16187d5416912426bf3112ff4c9208e30e9852f909c2e168e86604661a326c0ca00cfe064f834982fba270b6247052647ff013803e642c3dd29426f829343e3d161f31fe1986a66673751678174b0149912642f571ef012aac9545315685e210222d9088a6754f07d898ab0a4b429323f7d4c0ec4604326015b014b60a5e08e323e5d0cc08cc3464d819400cd40c9f069303ef129ecc8024a4da35d98932449c06a703cc91e168d9e884b0a5e8bbb0f5307d981f581f5e04004471a292d0a4c8fff4b35a1380941e101922b912c1519244bee25f812fc90b040faa640125a5826c60d7646bba1af11a9c06a806a981ac81b040d8a0365036780dac0dd306fd8382c0d6006c0036601ba01bb60deb06f992d94975648c004e3130749750880e044581118111d2f9e080088e342392292d0a4c880b042f0217c08600e2f43862387d175e481f452b8297898008d3a469da326c193c0ce30338109a81c36cb540711241b095b2387a18768c3c533703068623a8e2264122326c93c289560335122540974893d1c370716039b4ba8870981ca25d44200915ae0444655492a6010de41f608e10a4b650d120092d2c13630737a35d91aee86bc46a701aa01aa606b206c501b281b3c06d606e9837ec1c1606b0036001b300dd00ddb06f5837cc96ca0e56450582ebc903e8a52052b92eac0e5ccbb5072fb2785912a072c449e8274d19d48ceb464d832781a760c3b588e8c3c9337234e91a768c9b064f033b81a460d3f06a3920744f7c14990b48cb41188d0a4b462323ffd1f54ca1a240125a5826c60d7646bba1af11a9c06a806a981ac81b1406ca06cf01b480dac0dd306fd8382c0d6006cc03740376c1bd60df307c7a160896ca4b7f45058140891808772445392cc98ff0944973c70f7225bd03b0c1ddcc81f1f3d04004525a2d1d14bc11c643302330d193606500335034e81a4c4b69424d024d81d5c8baf0975270b22ee12d4c4e6e3b8e10048c46536f8bd7c28ec448504bfa25f95ee6487357bc8de6d12dc88a6041d0253893832c3a912b27860a4c85a446232229c9664851823fc321cd18060c16030512b5476c0861c42dc2319d5ed48c1a966908a72599214608ff0c873460b0182895aa3b6042dc2319d5ed48c2f06458118996041691188cbe3202610271c96220c67658d816e196268b9b05cd1212896404873644ba277d08c4bdaa08e485264531828c82e924bf20a4c85a447ffa1670182c09e344f121710ba5c1691961c16e20a4c8a33030509e2862325418633c9b7c960c097f44bf23c89118d2842953e75aa95fc0e8b2580915fe580503281f160ede95fb4ac31c970a4b657cb2b6d14b72b6a958285a4462332868900496962065035d91aee8efb46a701aa034e626df17af851d8890a06b206c501b581ba60dfb0358037ac12fe897e57b9921cd6f36af795ef94ad122300fb6a23f921cd2df88a468907052645318b8d50c145bf214968a5e08e32198119868c9b0328019a81a2e0c9f069312b088bb807ce62964578a560115fc3f0414998130480242c2235d989383f72224c876781a9c0f0f44bd23cdd1b3c093c028c0229c76c121ce0cd40c9f0693449986b524a31eb6c1a992c2a8d4e0231023081ad40d7690ab0e0349b091ab9da839b18353258551a9c04620461035d82362238a1aeca0f60d790fff44b7929ed0b040baf254603c191e06a5b32544ae078525a289c09b928a20a4cca1a4299014d00a104a826534a7a88525b28a146aa8a271fb923bf54ddc326a14968526478121f211f1c8a27026e024f49434a5b30299014d00a100f3d5703a2e9893ce0f1765318221d088892e3043f021f651ec20091ad48d6b435b235380d500d530353035f00d940d9a06e98377c1bf60e03036001af02dde04c204112672d08c4087d0b78043e817ce09ae4ca52213cb14528f1cddce8ed3684106a46efa1bc91a9c06ac06b5252c8437a8b08200299b94d120d3a469da34f109748c9b064f01940107e0c9a066d8339c1a7e06700675833d80810882688e90fff42c102ebc46aabf72464d2193919360c9e069d0722c1878a66e242f8c3b8b4b04d8c7adae2e20a4cca0f450bc9c087ffa16083c2c270b93c716153acf056c91030526450b814203b943ffd0b043e3e0a4c85a4462323ff817fe06000601016c81fc48efa43d22285c118c48244a3ea5a5826c6096606bb2f5b41a9c189d06de8374c15462bf212de07da07ff127a4935007cc64f107c88b35b27007d54292d12ae0a3b0e1c84ba8c70a66ea4e00f8f8401214990b488c464284023182534169608a804d8c9004bd6d2439b21c41aec8d7746a701aa01b3c06d20b3721ac0138c09fb57bc82e881864082242dc2319d114c0a8f031e1706a4d0a15b020d48ddf46f121bc988e60d4e06a981ab01ab40d5f06b5035d80d8406e006e7835f81aae0444645305b99114608a610ed0a4b47ffa3248175e0582240fa9cdc8e345b5c242248b7245c90a009180494124c31265d15a524d61496c938452b83bb9926e4931078f81e381d640e1e072d03bf12c7611c642b6059050864a6aa1336052664b822b481e56a9aa547d072fc76668bf642190221d17ee850805f1021dc0bd00f3e43c123bb9212295cc211108e34525a14990c44c938452b83bb992b48a1f0791a3bf90ad81cbf238ca24f453548bf64284010c817c4079c648b84c48293215b0397e471954d522fdd51f40bf64284010c80bd0088745f10596810ee07d624a3323601c3649441dfb0e1f07912471921229afd19850a4b42b60f41c397e3d0c086089ea00ee089b61dc5492d926d49311e25056c1e83872fc7a1810c11e35056c1e83872fc7a184306133648d3077721499168e8622648b015b0397e471945fba2fd90a1005e805f11240917960f0a43cc23d0d2bc4178b4ae61e428471a292d0a4c862247ffa2c6c0b1c07ec4649015b0397e471945a1aa3e817ec8508068fa221d17c448c20f41052642b6072fc8e32a9aa45fbaa3e817ec85080219017a0110e8be20b298596810ee0782646c0292d0c448fff47598f8391e448c92051d8255c21228ce343392339919360c9e0328033cc0ce806a0033c0ffc1138605160b3389ee88442337d19360ce308488f3e8525a14991ffe8f6a4773232480ad81cbf238ca4cf551f40bf64284033cd110e8be203ce2326c10ee4d6e1496c8bc0771a141077dc292d14160a061e6f05264537944c82b63d5585ada314d2bda320a88c03f7e149686224ecfa77291a468d26451e8326c0ca00d4606a10c460629c200908e485a4423102308104488fe454502298086c083b425422e1c0b80151a15cd3b361d9cc873823921499188c8a6305338148814863b170633a23f91656bd721aec86bc46a70354c1bbe0e0306f9841a82032419e0a4c89321d2848788293224c80ad83a50243c121a03f04587488c4106a26e5056c90c944600e4d052644992f588293224c85eae42054539a35d9146c051a06a73b1a894d0510420d43d54271d052652f9824c83692484c3535064e464fa1949193c06500653034dc1a840d271db30c238401211c90a4c89320471211111066090b516144601fcd447320d5056c1f25052646232319d148e1c3a5e4c2366d1a9c06a806bb035f622ec2d1d19ae0676069302d6d12843c6344f584ba8693034f03b3e18720b0c45421a468d27464d832980ca4144f4b770d268e3b0d32069d30d9860383018168e8622460f81838db94231813f8966808e10ffe23fd87cc87ffa640e4064292d168e862247ffaed980c200c1e05ada314d0b240a2a78c90b4763fd0622a405910e91ffc471b1c8748091f1f070a0729443a87194804831123ffd1a7498011a790e7288753b7e53b1058609b1c45d8293214280a10079453370f3da23007ce830803079dbd411c90a4c8c46428c1086514e689c742910b8d41486ffb6154c47e907d5a3ea916151c661ffec78a45930164814968fff63c9a39c81f548b3a02b011f49193647d744db91c9d3aca3c6a1626f5368f560e9f45898f5348f801e0a11c68b4743112198019f80d0f0689834fc11dc8ada0629b09940c1c1af44881215e1172608bb15370b4742d22188919be0d32069d0422061b28c1f03070314d1a848650069302d6d16e41d170e5f851040b709c9b17ed08e363cba326c19763b7044290513d0c9c8c9f4651232780ca00ca3067e81a2819860d12047722b68116d0ffa19340d230a278767dd7c460343b3e0e720c708a699301e8c3b468fa4701dbf51c98168e8e7207d531dd10ca00d26069e0a7613b3e0c3b460f8edf916b68d3f46a1a2ddc16f40c9b065181a101a0ef10611c68a4b429321889188c8fff4661833280cdc0ce2067b034181a160d1e0691035080d480abc05a12314d165e0b32031a023b9145c0907497f811288e6c0e9f444b822581e56c74203c1311cc0a301d65078d226dc7fe00a62479f228e84e9e0c674833a68110be4061878d90a4b44c3813702cba8bd604c122b2913363a3645412513d2a3633de080088cf05898f5348e4e078245eb0c460131c8aca441702a09113c8cfb46518cb796808a4b87ffa18380b300b42468fa3489193606500691834f03b3e30ee88c0392e769a30ee51f439e7638aa72503704a3e87a181cbf1cf3af41c0dc08dc246e1a43041a9c06a806a981a980d5c0d7c036b0374c0ddc0de706f73b5984012770c3b8842fd055da2ae912fc8a873a750a4b47ffa30d88c74467e236b91bbd0e1407084495c4608525a3ffd0ec4446044958296c14bc0ea607090393c1d540e9a074703a5c1d460e9b07270f940238c874e62ee01d215b70fea6289eebc2100485a4446791ab98d6029f8470b81ca80814040c05b102d9c889404724623318ec8cdc46b822c5a354c1ac406b6037b037cc20be044445fba17c110ec8c720485bfbda2c4031098cd60c4646f98381817ec9d5917ef0802633805a4840131a858d50881b02070207a089c1d8a352cfdc58b7f05921004c6a242082a8087b9adb88525a1d8888c08a5b052f11a6a2e55179471743e3d1ce40e3207a983b0e34a5177047743eec1f7c0f7222ee01f588e3411c91d5e897c5d41236390d908d9246a70354c1aac0d7c035b035e8110e844442382242c863c1d888c70c673233b9173915d4456f8aff467545754566a2e58aa022ea420090b48a9f8453d029edf7b519448cce905f46a9836fc1b8605521575465f46a70357c1ad40d76022222389114621da188c8dbd02a902ae91b8686e246a9835581be6070005fb22fdd18848c868c9705421cdf2fbd90dc0855246a70dbd86232372c1c06056e0633a181818ee0c760621a37f95d6286a81ec981ba07b1a88a30ae544908b750ad22311c6288525a3ffd88c08927024a024a812560a52052d829781c9e3e5003a7309290b0045570ea10a4b47ffa1d8888c0892b1d3f08cf22df015b014968fff43b1111810a600a5b052f117298c14888a07070394c0e640e6a073e01d000e788e6e48e3216001986c5bf4cad45d407c7a38c88c00853a039a03af00f8007c422ee449ea2ff2766c7df43dc81ce408e3431123ffd8bd445ed07a9847191636058e076582cfd1a3e9e71464d83269fb9418890c500c52238d0cc343280327c1d863f724c8b042e0707838581c4c0e2a071e01c800e4811c643302330d193606500335033f8193e0d268af30fff62e5917398130871c42c00e2e83e423ffd0b003ede8b903ffe8b8845c68b8307bc42c00f6e84012207a2bb4200908203fb41caf0eee47b9c2f98d783f728575115988ade0ec78aff05264623215b01264459c055db16a01526c44f22c402fdd188485ee02b30185008888c6748c40d6a8239236dd0db88dbb46a701aa01aac0e0306b5835dc1bfc0d728b1d04724370237091b8686e246a701aa01aa60d56070181ae00d6c0d7a0380059140888c46611c50dba06e182a4c55dc37fd0e008d5306ab01ad81be606e202222f6185fbc292d1ffec4604493824ac8af03a7e8ae83ffe0b100e338aeb3f911c350f768ae53f721ffb1e9c9d8f0ba6d88c4ba2a10048a4b47ffa207c0820446044958393d0b10f5a210048a4b47ffa2c2c0ec444604493812501254092b05290296c14bc455742083f6e84012238d8a62881e02170383c1c2c0e260715038f00e4007240709223b90cc08cc3464d819400cd40c9f0693114c929ec85e01745238b91bbe8de3624e112641a9c0d56038721c410da00dfd06cfc4258a4dc113a278114998a588eea45e144909d8f108151aae92a2435601bc97454238d0a4c85a4474b83a8c1d360e4e038401d2183b408ee45e10cafc198491672249050dc734092a215948327812fe897e6242837f51bfc8dff4ac6025583ace0d4e03540354c1d2c86b206c501b581ba606b0036d113e014e6af7904b722e7c5bcc2fca1004af6a5374820f0109e0426222c2306857ec238d89780ea6075503a681d1c0e97075183a6c1c9c070820ed023b90cc08cc3464d819400cd40c9f0693113645d7085e07cb30526624e0767889323f72074921d290978897a428c03048127844c057452377d1bc68d4e06ab01b401b640dfd06cf813c114e6ae75138f327e199983a4d12ae3a5a8942c4a2225b912d90e6902620e290262893e86604661a326c0ca0066a064f834988130880242d2229e814f80ebc03e001f108932449c0793b10e03c0414ea04c5026189343dba5d128f4b07be11c6864f8fdc92e0417822484fdc9588436c90db48d4e06a9835f00d7911761b1cc45c1b25445608a80e6811bfa8e0246a701ab01af80d7b88bb052644ddc4808293226e970d423f908700b2b4f47130712fd0802423921499188c851a051b023f918ce887e0441b092c8bfd1194525c377d1bc486f246a70354c0d580d6a06bf0355de9ec513dfaecff89fb1c1a981af8f52a1216116284840a27049e992486efa4d848cbc14990c980f73884d169a08e50d4e06ab0380c0e00e6820cb80cef24bd05264533029a82296aeb106bfa5bc5cd0437cd4f428d5304613f6f8b958fff82932311914cc0a6a08a5abac41af88d7f46212310d1a9c06ac037c0381c17ee9d2c17ed30e71fb940918293230480a3008a705732373d0dd08dd246a701aa00d580d9e06d9837f81b46b9ae110e92e30863847083ec4423829321461d92d0971154c05e007d7441983532355d1a9c06ac03792fb79ec08f2f82d22311988008bfe05ff831881c940e8a05af831580ad8440c1e900c3e86fea37f91bfe8d4e03540354c0d4c0d7c06f581ad81be63dd37a2742a5073943fb85a3a15e153ea2bbe1c6407d607a983b0c86b042f547ffa233c87e28b031f570fab47d983ebc1ce6052661b610fa1137e3e4c84bf0a4b61efa27fc14141767470d03bbd1624056c7c9f0eee48d903dc85f94056c07ffb0e9d1664059802002238d1496852645a3a18891ffc0fff47d522c487afa8a12050b03cf911742fba465da32f1197aaf4a464d832780ca00b3a0795a32681954065803300348c1a7e066406a3834387a0288ee4629a15a9136e089714fb2f54010f60604020422d6d12b6f5fe87380f7207ffabf2816848d1f46912326c0ca00c9a03303b63a1cb222e80a4cbe4c1ebea284879f41001168e846c465da32f5193606500330033f01a1e0d13069f8348825b8302461c2229dc0a782bbe168e8ada02bc22bbd0b94054a1f260f5f508008a4b429323ffd14dc0a160795af4050a50436f459302a6d108497ea8550c27b42a13b628525a14991c4e07a607aba13800ad80b1216dc272fc13fe0a6e02860f4301dcec28944db813701e2690781dff08e34525a14991ffec2fb456910bd586528e27073301e981eb48b03219703b9d14140852042b0513d19348c9f42700326c0ca00cbb066183d5d162441d0547d029b814240a160443a3ce90f248877045d0235d112e08ee451e1558829321430137e42a245890f578719839cc1ffebe4c07d5a2c0c1ee405264270074e57cea09ff053702848142c0f2b4471a292d1ffe8faa477730c0d1e7ca8fa0a27a11a0112e088743272327d10ee0c9e032801998198608ee4599028f048d43bb9289e8c9a464d832ec6066235e1b1c95ef66ab0f7207d9c2f78293226fdfdbd0ac585e442f36157874c9ebf0e9f8467c2ef82002104a151d0b001f5e052647ffb0b1115fe39c4458184e4411a6046a038e0f9cd09c0056c0e9ca513d51f40a6e0509028581934864e464fa221d1e7e8f2e464d832780ca00877066f833a819e6067203370350825b842440783a1300210a106c1e3730e70a27846c80ad8f9de0a4c8fff4713839981ebe0f5a47aba2c0c09c0056c05890c39c5b70944f02860ee782b601eaa156414991434f9f215262ade236442a84589109a47cf439d81c6c3a3b1f3f0b0e03d54282820a0ac682d22ff383aa8428b44bfa37f90e00958c0354035581b0c06e21f4a2171055dca3e8397e3d0c0443a2fd920f0087705f104244789cfcf92bde7522149685264509028581e74879261363d4482932138213fcf53c293414997afa8a6e84d1056c210b0fff47d301f480e700718074f23ca984e23d0d459eaa578525a26dc09b8078c48428f038529814b17a2424f426247710996c39cc1c663e591f5508e34525a18891ffe8b262e8f139e1c9f05264286015b0e9cc11c90a4c8fff60e7a2bfc2364424e423e023e81cdc858005830393d1434f5a20a4cc237450d17938463907987ffb091c5eb21d3a1ffe858005830ea28525a13701496862245138ffbd127a3ff004eba28f413040c5346351e5e8239231191ffec227447e81440144407b407aba1ea1160c074c42932817512643e095d1505a4462323ffd84308bfe05ff818c01c940f9b431021600160c07e44b020eaba103852687ffb07a51c7a07ca47dd21600160c0fc343a9308115d148ddf4379235380d580d7606abc205828c0229c4f15080429341499572c4200049941fa86bb235ed1a9c06ac06ef838088be4200911c4847044530118841141499296841eb08be2feed0e008d5306ab036a81b5efda22b1814b422f908024239214991ffec1db44310218c1c5c8e3645830384912640883605b2f5ba0e98f8f8701a38191a9c0d5306fe837885d14f4fe1ffe858005832e8597032db8a08790501236407da073901ea81f5c41a845e10ba29294294844a4f01df00e180774077301de81c340ef207570377d1bc486f246a70354c0d580d6a06bf0355c835241ab1f3f81d210b14114b247d3fe25873bff29ff88fff829323ffd1f660eee4286106751c1c0e6a073e039b9826f05a20a4c8fff4286106495eb607ba038d01f701c6c07c860c241688719106211ffe8e260715038f01c5cc14e456982b49ff2c1f5883068f8f47ffa2b4dff043dc81c64052660bba14307cfe8ee603bd038681cae0eae20b68eeba0b403b980ef40e1a072b83ab81dd68eef57ad81d217fc4c058187381dd9761d004e82c688cf1cdcb045c73b43509ff0c3d4c829c4147472981d001cdc8e764727aff8919348c9f58739016019360650039c2e73c1a3e0cc306a11051839e438580e400e2e47092ff8961ce40587fcb41451f1f12dc60490faf20a083a7d1d86ff8a61ceff821f1e8e7207d9838c823640fae03d5104d51ffe8ad20569a7a29fb18f9fc736a4124423921499188c851005110389c1ccc07b407aba3b9d0e98858a05e13fc1a08e03be81c340e570777a1d210b142e8b391d0bc2208b104451cec8e4f42c53fc487dfa3aad0b14fdb61c6caf5b1c250faa57ad8e9f829322d1d0c448fff44b7903e50b540628071f01c801cfc074007af83f381fb80f9647dda138081300ea65feb22169ffa4238d81c88476050d8388c1c4c0e62039903d6c0f640f6607a7a3d5981d4c0985bdf052647ffa138081300e975ffa398187d701001819c880f0709838580e500e5303ae03b2c0ed80eda075f23b1981a8c0985bd3052647ffa138081300e8e5ffa3352a01601ea880a040c91f1f2e8b5b6f11b20293302148132885a205aa10b81c1e0e2a071e01c901c940e3647092f8f97ee4b0e7050d08111763835aa815a85fc072383a1c1f0e07ea1ffbac39dfb95017080be409a2053a1c6981301c227ee48c9a464fa326c0ca00d1f0661835083bdc1e1a20019004c8120b7ae80cc1cea1ce5025e802a149a1c66408c07d9838c87ec640901d3f407214970526450d024c880c43eaa149685fc072383e1c0fd43f632039254fa03f901e90bf80e47074383e1e03dc10b81c1e0e2a03921018203ad01b81ce40fb3071903dc814969e1343eb0a7d13c2c0a5f0ecf3a6182932216880b8405f20323019880c0c0150e110526600a8e4e838d01cea030477c50b15001e80b0fdca0a4c8fbe600aadf3829321ee91d34c00654fb0c9a464fa326c0ca00d1f0661835083bdca90610048472429322228111e04480707039a81cf807440745039b91cec84e0201f2fdc9806ab0e77fc70a4b42932fd8c1c9e8a1a02c50f5a17ee28a5f73690526442d0fdc91c9eb0e7050d016284088bafc11bf0ad203d5046c81c664026474540168401211c91ffe8e33200b2223c08900e6e473b22b4c7fb407384727a16284178bafc2dcd400d1f1f08cf050d2f4f975ca17685d14a54406efa64a1c5c414991ffe8ad31fed0ffdc09c0ffe6247cba2a0b142e8a450d129a86be235f91afe8d4e06a981ab00df00de207038ba2981943e794accff667ba6953e15a40ad34d9f0ad20569bb2d9c5c077685693b2f8a2a8a4b8525a28192de4261811fcb8ba18cf0d8e4364235381aa60ddf261f2a8b53c08718856b873899358400896e398d97040f9e871d039e81fa60ea3587839ac842d26cf96f809b3c1dceecb6168e862245ab031481ebe0f9643bd22169c60c36390d908d9246a70354c1aac0ddf06f981c01043cff00293411c908f808fa7f6909320a5a029cd27d4feee1886bb2011c506c806ff8484d7ee625fe74f212135fc0097f8727a4e7974f20d7646bda484d12fe8d4e03560377c1c04fdce0a4c8c465fc883848657e34035af88dd2d14d40a631bb98e14c34ea388704bfa696c2bea0c434364218e81aa60c6746f9844305f94200908e485265d3c8484d12febf8044310218c1264088346b521ad91a9c0d5306ef837fdfb9c200974f63f7346fea38091a9c06ac0353035f01af6114b04712fcfc2384b82c2d249f7c2004e6354b0ae6620d7811c27ad0393e188c86300631039281d14516e0db40d920eb50b8680a3846ce1ffe8b0673670aa61facbf5784a58258c411414991ffc04e004df0ef782b6166b894d3a8b9fa08fb682d2262783178bf4d05fb225fd173c0d934c590aba840121691313c33b14c5e22fd9083405ae05cf812a912fc954e1b0d14841f98166b8213121f8401236380dc01d0844bfa25f915768aba4379220e8109e4a9a12fe897e425338bf8401214990b488c4643260fc1d0938093a075d83b3c0ed4076e05b103abd137e050c04be236391b1e86c846c9235380d500d5306ab0380c1bd60df3038002fdd17ecbf0c42f70319d190c3f0818850c4642f8231c818868b121d8f08024293216917d5a8e2b073583d381efa0f8207c502058103405b005b303ba9137e050c7dd70c4642ad21b811b8686e246a70354c1aac0e0306f981c00e984a2010dc08dc246e1a1b891b8c8d4e03540354c1aac06ac06b9835f01b1406d206fd8380c0d700d8606d101b681be60d7a03800364c17ec921344bfa12a97d928b1608a58238913bc5de2188cbebc0633a3218191415084621230fd161c04ec04ed827ed2bbc119a08e485264623218a814660c0e1388a310d161c0b12030d227d813ee27264ebe8a73829321691188cbe8f42f302f381c840e8205af03bd90bf089bf028601be11be48df346a701aa01aa606a606c301b201b86097f5f480200915748abb4e9f26ec85890fbc829321691188cbe7b45ff02ffc0c600c62072503a2816be0c56077d226fc0a183d1e4e230526450d014303a442c59f22c3eb80a4c87aa02700f9301ddc852642861d3982932f5f509c00a6e028601de17cb23bbe0a4c8c4645070f98814e6852205210319d0be8060a62ef047242932311914660a320633a712111fc8be738ad05a442b60f430397e3c7f5e8382fdd17ec85ec7a8d0e9b7afb3c6749608e719ea142c487d541499126404e01ec28f6647b6cf74208e48c464288028881c4e0e6603d83d628401211c90a4c886204318f7581264221a185c08c610de8afb85f104d29ebe106a8453811c90a4c8c465ef00bd5c118c17d2046f235d91a9c0d7c06c10f87414e68a4302910f82011fc8c674595bdf1823921499188c8a630519828c818ce88fe459b04d2d190c117f42f9021f017ce96fa28d4149a0a4c8ffe076ba193076fc6cd86efc11c90b488c46435301ac81af80d9e036b0374c0ddc0ddf07018f5b411fcbb604633a17000c1405b8571a896dc173413da5ed50c464353035f01b3c0dee07018583176c08c67488f035dd0c1406a8171a836180dd013e976b506d046d1235380d5006a606be035dcb06414991ffc04e01fb7052647ff01380391414991ffc04e01fc5052646232f6e91af88d7d46bfa35380d5006ac06bb036c81bfa06ba0703829cd18848c434b228319d09dc0c2a046708de82392149911fc8a327b59052642300f6b50da48d4e06bb036c81bfa3d9511bd046009f904724623223f9114409df4368236891a9c06a806b98380c1aee0dfe0b228237918848c43446723038a8cc149914660c0e175897788539a13b8621c11c9124404900443a11c1294a1ada08e488fe46be235381abe0d6a043b044482b30abb82932298c4c2c88a2500d08a7547f05e07afd0a9a108f056c7aaf056c3b41080242392377d1bc486f246a70354c0d580d7606bf0355c08e088e2445101148917c35a90d6c8d4e06a981a997a8c200908e485264447811201d14f56a0ad805264499013803a300a734ea4257bc6d941cf112643b1e11bd0526427029f89ea729aa8293229bc14e41ad42033089a32690a1a74db086e521b296e094d05104e55411c90a4c850831bd05e835f905b84615bc719e4d0f4ecb35c37f51a9c0ddf3955117c4b8439a08293226f1e4ac46c80f5407d8029321691188c8fff5e86a16d816dc0bfe05ff818c01c940e8a05af831581fcc864c1e9183e6d160c2d731e79208582f0015b07a3e8b121f7f0c3e46fea37f91bfe8d4e03540354c0d4c0d7c06f581ad81be60bf74ce00e2e0110e84445e4905f087d73d0186efa1bc91a9c06ac06ab9cb38701a38191a9c0d53037003789e354149979fc864c1f6d3cf65e7da17807db43e3d1ffe8b0616b98f3c9cd0c3ed90ec40e330739bcf1856926cf87b98f30079d0bce91e758eab9e5643ffd160c3e3e15ace93a7982bccf12bb8eab879440a4b429322d1d0c44878247d52289c32840b1216dc272fc54548b5b450902fd916e439cc479f2e8a5147a7f3e1ffe8aff0581815b00a4c8faa47d5ab165142439cc4e5f82fdd17ecbc732e4f2aa81f1f3ca51e5622a981f54852647ffa2c4854728a6e05090f2b4795e0f3e47cf2f1a516063a281f570f3e5d76b27f8b67132d87ffa3e3d160c2d7312e183ffd160ce5ee1ffebaae45833aa8869fa35090d448c9b03280329819760c9f549b0fff4583bb648623236681c06b9a2338004444443a200908e4886e021c042c4411420090b488a7a053d829f01edc856c02ad21b811b868d4e06a98cd441be62fda0ad81cbf05fb2f1d078ee8e0346a701b81e354311918ce861478e30ddf46a7035a9d25c5740187c870046ab01b89e354191934da2fda0ad84da276d030e739f70526460902858621c2f4831c4301c275430e90b7430ee0800862247ffa603d731a8d1f43482194019360c9e032b032d819f40688034d01a081a7e066406850351c15b43c311e20030e941d8b0d9463502c9862268412020a02af056541001168e862247ffa1838183e3b7e0629a2d6d1878859205e902dd81596841262270a4b45a3a18891ffebba9107621838183e0c5345ada164814544bfe11c68a4b45a3a3ff81ffebbec5df5830e9180e0c061deea14a077f88c9b0655832ec198e0d1f06958eea41766a5fd02e302e3c1684bc06047724a2119848c82464f0d4b8200222d815e688d7468b220980ca0085b4667020f448d42d1d1a4631fd77250b4743112ef7477d8860e060f8314d1a7e8d42464d819401a740d264e2f0c3b469d234ed1a7a8d3e464d8327819460ca6068781990195c0cbf056d0eea507641001168e86225de22198119848cc346632326c193c06500653032ac19760cc7067e81a280d1006a21dd482b6818a6a5fd03070ee6c5774100111c68b4743112ee9018a68d3f43502350919360c9e0328032ac19760cc7067e81a280d100ada1dd4823b94bfa08b6105f22bbd171c042015370400444b8235d3268083e10b7040045a3a3ffd0c1c05981dcd2326c19f83b9242103b7f82002238d19760cc71dc82209832681a0f11af0d0f056d110282002238d14968fff4655832ec19e60d1f069d0216d16848c3a441f02c9811ae88ee4274175a85c78a9b85a3a18890c1c0c1f0629a18085adceb011a468d264693a326c0ca00ca6065dbb6a9d7c2767d1a4c8d274328032981986065275e10cbb58a20cbd85a3a9ca8311495ddd77432f5d7845b382ad429cd0a4c8c4644f32277d0c141aeb138f2e3212a50d5b03740376c1bd606da284b0a4b47ff01d510a0c3f8e0b488bba05df85b8831123ffd168c92480b450bbc768d0bbc05f7817d817dc0bb635f910194701a38191a9c0d5306c703788eb543ffd1d168b071c9d0c4643210320c57ec311919160c8715fb129a0b4b0510420d44be615a61d771f3d26cf077b27a28401236180d9804cc44cb210684a9c229c1824062044f1230b84e3c35ed0d58380a1aecaea246a70377d745431191c0615f04b37047242932228c11fc8a430539a1b691aa606bc26270d7c46bf235fd1a9c0d53035601be01bc46cea7604841804a187a5c55741001168e840844a32211816f82aba28b8ba2a0a4c8a16050d074a9d6029c5475b60d23461e2326c0cd4eb820b80652a1ffe8b035f7b1d9f75b70a4b451daf138471a34e91a7c8c9b0653032680cc00cbf023621168542e23ba168e897a425e22dec4f7ee95e168e86224c91895dc18768c3c46038301816b68b96060d863d8629c2d1d18442fba445d030e919768c07064d82d6d1a1e0d1305c782b6894b4292d09b8e8de168e8622538a830f118768c1f030702d6d0c040c53469fa35090d448c9b03280329819760c9f5f7d0ad21d5422a9873660f731d360e9f82b60f8f8401216917504097f44bf24990752e8d4e0353036285c341d670411225b910740ba30ab9052646bb0373c1bb408e248a5a24bc092c0d7e54582354c0dcc4d7a114e3a820eb521a991aa48d4e06a9835d81afce9f21b1c8d9246a7035581af80d7a08a588e286f124a60a5a436390d908d9246a70354c1aac0ddf0701837cc0e0011460bbb0bf297550526856b83e3d1d861e3f07cf2785874c2a70b05d3051940ec4e952168e8fff4f0b0c39c3c5e0b4642d12692519360cfe3c510b47461e2bd4061dce6e47db412d0909c1f210b0c3e4a0a4c8a6f36e7052642700e92029341b81cf3c25fd3ace484e74768a670535829bc14e410194cd6838191c0e8d530356035481afee2e23b867646168e895f42e41b0393d4a7c78525a188953e0b19d464d832681a461d9f18cf2180818a6a564451f9c389cf20c468e5f8a3e9cf34149914de10194701a38191a9c0d5306a91ce98e5f8a3e873ce86e046a70380c4db0901905fb220090a4c85a45cf3a1b811b848dc346e3235380d500d53035601a980d5c0d7c06c501b581ba606ee06ef8379c1bdc0e030b938356c1b0c06e806ed837ac0db40d930a12a6700141e0a1302222221d73d88812020d0e0384bec20090b4888224aa026e19cf10fb688c339e084012a5b9ce9c2f9ce5e41828633c3ffd160e3a7e26d0a93206f127258443c11c90a4cb0db05070271c35b6087644550243c2ba4a65c52d80822443704448293226fc0a1883ae1ddc8faf078d21e091e5695041e7d06e04af7932087ffa1d4116063ede111e044811bd15e40d4d0b13265b0526450b897c9344aee28ecfa73797ad8faa849e0759c12ac55e6236459ae4148292e119e39af2cd7097f4e4d097e88d901f680fb007aa73430a4b47ffa32487314e6720da48da646a701aa01b1c0d4f258f0762733d0c464585913f83eb03eb9cc0c292d168e86225c7e8fff820022d1d7310398d4559215610ca00a96054b8327c1a4c77ce19860d2206a130248525a1419cbfc33f90d008c9b0328019801a7e0d2260490f720739b97b8525a3ffd19241aba4e170f5302932e4d5191c0a670535829bc14e4064c080ca66b41c068e064703a35381aa606ac06c7035481bc40d7f1cb00e5650e4007c01c5c0c5a83e94292d0a0c1aea586fa1f180e4c26df3ad519ec0d5d0e4c872a48e16075e0e2e03b042d1d0c448fff58630e4e434869d9d465ea32f9197e8c9b03280328c194c0d360691034081a7c05a242ac23ed91876a67b02e5031f461349c2c0f8c07261c5c07d49c608e43c1d86e4c6157cc5aa1f5e0a4b5c8fae4a10a0c07c603930b82062581f5214968fff5c9223249c9146ae84e1607c603930b8218b6ce41472368a4b42830fb69c65067b034869d9d465ea326c0ca00660069f8348861e28e335c110a4b45a3a18891ffe8ba61c828e3e91c2c07201c7f07268525a2d1d0c448fff475e01f000f8c8c920283067b04e8e6a3a71ce30df076183ebc719419ec0d21a7675197a8c9b0328019801a7e0d221c752e34d878c3ed94f0c1a961dc70a4b45a3a18891ffe84e41c6922d5c16960c4a07ef232480a0c19ec0d21a32f1197e8c9e0653034cc1a7c716615aee3261d8631a2456b8e32435d438ca077726a587db4e320525c94d136fc294c14968fff4647819200a580a5f65970c3619a9b8be84b385b8871983dcc71728bc2716f0438289138ab716f0ad73aef0fbb1c59a292d14143bbe14968eef47630821509b80a5f0783267b194cc1499188c850c17040d00d6be2374b45350298c6ee638530d2d869d4710e38890633a28dc18ee063a1388a25fd08e485a446c721b211a9c0d5306be037b80d6c0df3047f22fc9703a220e188c862a7109070046ab036484bfc169112fe8d8e46c7a1b211b248d4e03540354c1aac06b203650372c1ba606cc036a01bf00d6c0df3037602b6c1106b86b5c300960c2dc4200908e48bf245f382618132e051c4477821fd1096042470b305a447ffa167022188b8202c621851388c31191ffe859c0643019106a44451a1004b83c4701a1c091c0c8d4e03540354c1abe0d6a06c70369c1bac06f806fe835981aa40de21bdc0220d12fc9308042537798239214990b488c465bcc0df311a9c06a606be036081b140dee06fd8e00d0c540a36051b831dc0c7408fe5c0e21b211b248d5306ab01ad81be607000441a2fc94e22887e396905a444bf2b8683ace380d46ff237fd0d500d53035801ad81be62f7905f922e7c4b7420090b48a7114621a2e8812dc861a4425010980af4249a188c8c675bff84c21bfa41691188c8d8f4364236490d500d5306ab037ac1be607006f83097e570d0759c6fca8dfe46ffa1aa01aa606b006f581ad81be62f791bdd854205f9416916fb285ae05cf8960d0df88dfa43540354c1be406f61bdd8bf2840121691188c85b844b722e1c0b84084a1388a220d190c0d6f53ad0bf282d2231191abe0d6a06c7037581bd406f806fe8dee018ceb7bb05f9217c8190c05b845c38c3f82d221708099017c208e4852642d2231191ffe859c0315028d8146e0c77031d02fc94e228c4342e7016310b70857a057b025386f368d4f46a921aa01aa60d8306f7835f8325417d21004882257bc897e8401211c90a4c8c4646efa1bc11bc48d4e03540354c1ad40d8e06d381be01bee0dfd06b3037bc1afc088344bf221286dce104b1bbca18a8146e0c77047f22fc910fc17d208e4851c56d9823bc17e489ab10ff05264623214601466375f46efa378934b68d4e06a98129813b60dea037c037f41c0c05f01388a319d190c2fca0b48b74d42530276c129605b85ba92380d1c0c8d4e06a9836381aa475aa188c8c674613830fd2ed0da721ffe859c6b690802429321691188cb6081b93229983380a74f06be235f51afc8d4e03540354c1b1c06f806fb837f41b160def06a9025f912fe9308170d072683ace36e704b7216e1102413e905c38551918ce8c864e23047242932d8d06d10b6ae1b83a36391b1e86c846c9235380d500d5306ab01ac81af80dee070181ae00d800ddb035b01b681be606ec03800220d14e689221b288d90c47f416911ffe859c04bf2db311a9c06a60359036281b960dd306f70380c5c341d67056d8db8011068d6b435b235bd0d500d5303560376c0df80dff06fb0db9c12dc85b84b06b4ca82d2231190b5c0b9f05d10960d67c42fca100484724293216911ffe859c0425021fd12dc892204918247c17440ba30539a2bf80db48d5306eb837fd3c1c200908e485264623235a81b640df706fe8220d14e6892204250135010fe8d6646b3a1ad10d500d5306ab0353c0e0406c6036c020893ace096e4525225380c54960e08e4852642d22252c094c05b85b4e235381ad40d8e06d90220d12fc9d6a4539a2488096804b266b3080247ffa16700d4c0de70701872683ad488224364236491aa60d56035b01bb00e0008834e862212c6ca6163210048472429321691188c8fff42ce025fd34b00d8e46c7a1b211b248d4e03540354c1aac06b206be036781bce0dee070181ae00d8006dc06ed837981bd606b6036d037cc0dd807000441a29cd124408fe5b28821fd6c86881204250212c3a18854802c62d94c0b70860809f482e295c60319e3af80c2b4e23052642d2231191ffe859c05238135818ce8bf24639017b04e228c435a9485b8840121691188c8fff42ce021fd102408af02442165918e60c7609f489c4522202fca0a4c958c1b12025fd1b1c8d8f4364235380d500d53036501b300d6c06da026526aa4441c1691128e094a02dc2d8550d4c8d5246a70354c1b1c0d9706fb836581c0c100b6c1512cd0984236391b1e903306a701aa00d940e03036601bf0130c14484b07080242932377d0de08de243792696d1a9c06a806a981ab01ad40d8e06d9035981afc0d5704bf2670011068a734425013517b5420090a4c888202200d7011bbe86f046f1a1bc934b68d4e0354035580d58041a06af835a80d840d8e0368036c81bd406f806d7037bc1b3e0d5704bf2208912c60966025a0271c6b820a735ae52264817e49aa50be90472443b2d18111de090b025309c98149485f0354b098f5ef30472429323ffd0b38355759b28d6c914c6090e028c021d91296097f59b90d8e9ad72d265128e1a5a0d4d08024239214990b488fff42ce0d6110d4c8d4f46a921aa91a9c06a806a9835581b1c0db206eb037f40d740dae0375038181b9c097e44bfa29cd3a188adb020d012980b18887642dc223bc185604b404b3812c8174608cb13748afe8401211c90a4c9d6a46c72363d0d908d9246a701aa01aa60d560357035f00d940d9a06cf01b581c060da206f5838280db40df3037601c0009840a735aaf0208910ec88ef04858243c69b68bea1a72a12992fcc200908e4852644a5820cc086c1ab813bf08024239214990b488c4647ffa167068b234741a4c8d4851024041a021b025fd1b1c86c846c9235381aa60d5606be036f41b960dd306f70380c0db40df3037601c0011fc8adb0539a577809240a4602920319d27d205b85a9402fc918e427114621a30ac2c6416911ffe859c0afaa46e00b9c0afe0b190802423921499188c88225a84a35381abe0d8e06d90551910ec897e44bfab86814e68bea06450243c096830cb02fa2319d2e1637be08e4852642d2231190d5c0d7c0365036680dac0dee070181308695888ef04878d3291b1e86c846c921aa01aa60d5606f5838280db40df3037601c0014e6b4db45f50d395170405ec1388a321c633c1691188c85b842f8212d00c540c72026c09c450c2c292a0b488c4647ffa167017e48c8a08a32319d0b188c7a4605816e1173e0be605cf02929119410a20a4c85a44623225f912feae1a025a016e1170e05c21a568319d696e0bf246450321814e68c3f506306da8293231191be686fa46a9835581bfe0db61388a321c539c5b249f4c11c90a4c8c46443b223f90d608d6243540354c1b1e0db306f90361c12feae1a0539a12a90a4813e918cf08024239214990b488c46443704c210870082246c72363d0d908d4e03540354c0d5c0d7c0365037b81c0606cc036d037cc11fc8a734aef01490148c0c6744c302f7827d2099645f9216e1259a0b9e085108024293216910d4c8d4f46a701aa00d840d8e06d901be01bde097e44bfa29cd0834346044c90252824322fca0b488c464255255190b5c0c8a04d505f48401211c9121c344e4353235381abe0d8e04bfa263c083421da68908d4e06af836382610341e10ed0802423921499188c8fff42ce035f01b040dee0701823f9685a886e098425630146c082243642364918ce8d5306ab037cc0dd813b742c62231c8bfcd07810ec86b046b12358d0d500d5306ab0363c1be40d8706d5825fd5c3430c50a39080242d2231191ffe859c020d020d812fe8d8f4364236490d500d5306ab01b501bcc0df3037601c0054b0051c45f9244510c74058c5388a2e28893c200908e485264e758ce906766b3e145350243839c4122c46a7035f011fcb3e70443a21f01044841a0437025fd1b1e86c843540354c0da80df3152c0bf786b5a9b750d500993036a2a5886390c3f84012169139c4122c46a701ac81af80d9e036901b581bdc0e030ce002718678c8d5306c381b202610097e44bfa10680954882242e1021284dba221e100484724293231190d6c06da06f98221d14e68bf745fb2430412440c8a08db221fd0be8884a0212257b89162725039c4044446b5a1ad91adea6dd43540354c0d580d860364037d82610aa1a66f21d680401211c90a4c8c4647ffa16700d4c06b206be01b581b960dd303770380c33800adb0eb521b211b248d5306ab01ad80db40df3037601c00110e8a7345fba2fd921821d0c4491032280b1891b6443fa2cdc185c08ca04258afe829323ffd0b380a630e71048b13ad48d4e0364236491af80e0307058354c1aac06da037601c003a18aec40b190d5f4358235380d5006a606ef8363ceb5448b11a9c06a602222cd58eb54353d10fe86a81acd28ca0d910d8e497986c8871983dcd9a6c31191ba60e030b070c678525a14991d86331944ff814b814060a0a199003ebc1ddcb1de17040c9bd5fa08fab479f230480a30094718622696c34b004f0583fa27cd3a7c11c90a4c8c4645858695426f00c434a8c067001bfa8dfe46ffa35380d500d5306cf036881c1406da663f0bc21ddd0a7357260290c18ce88fe45ef30dd8525a2d1d0c448fff59632323c0c900a5302960297c65f88ba605e10cbe1659685e405e502f2c1696077a52f70cb5919348c9b066f876c9625a04c6443525a387d7881a05f942a57635108e345a3a1889174c0bc21965a179017940b4b02d401de965ac8c9a43272327d19360c9e0328032ec199e066a067f076c94782312d067e8330c11b4846c44bd21561128c8897121288ee8200276ac12f484bc5169232f919460d0202ac22ac9108c79920c448c534aa6834fd1936767633d832be07772c7781f5e30c61f570aa215fb0bc25c110a4b45a3a18891ffe896f194d0c9b9157c329c45d30690d19788cbd465f232780ca00ca3033e034681a440d0205a322ac9653c85e405e582d2c18940f0a4541a165109b86d2e1496ad01410b0a4b5680a23087d783ffd5ade1e13194122e985d149a4346efa32f5197c8d4e03280328c0dc80d22068102d1915648b23053e83e7917be08730ad10f9e45ef89a4c5fbc421478d42c2c34aa137808be267001bfa8dfe46ffa35380d500d5307018382c1c1406da5c910fb318f2227fc0f54c9a610ae0853081108024525a16911ffeb2464499812701274070a072903ae81d7a0ece076983afd1d1e875847612281c14060a0a18ec02b4c0eb48eaf4f0b0c39c18240bc204be2c8581b24946706ab01c01388cc7c063ec0f8f473903a7d14968a070501828281ce60e3203eb0c8b50a740e2b075e03d2c0f800eea43c021ee13c2c0bc218738c8598d4438cc1f3cb22647a503df80ee8b1de2ff50f5307d78785861ce32150bb3a1dc11d5c077246090c85835deb1a84585830b85d8cba2a64202d1e168eb1de07d5a3b0c0f04980f4c02878bd1a3e869046912326c193c065003410343c1a140abc056d0c7f108680a7f189001559171e2d6e08008b47420428311152e0b8e25810fff456903e3d15a607b8038c31df873903e3d1ffeaaa5074fac7a01f5e31e71f3d0e3a61e10f7207a9838c98ec439c80fac0faf07190c7747cf49b3d7facc71c29343d4c63a48e9f47b903e3d08008fff45698215c10a630e761ff0ec3074fa1001168e8fff58e2a29d814ee07b645698c4c02ab42f080a18bd6a1ffe8f8f45698b5bc618c1e160cf60c6e5174c0762071981ea98dc4af6c7ffc39cc0a4c8fff58d42aa0c168c85a24d24a326c19761cfb07b983ead1ddc8f3e4507af5a87b9814991f568f2b4777228597ad43ffd6198316d4c818f9e91839bfc82002238d14968cbb0335034c81a7408da42362c5f10ba81d9f42eb01a491a4ea577064f0329819a6065212d8829895428051604772968d1814045a0459820b812e684b044cda9f085a3a25e918788b7b04e91b2184012357c1ad406c2036801be0088885fa56932106975a4c4881ea60f9e42002238d14968fff58aca1018101c088b0475839f81d0c0e8b472721cd9192405060bed9a6a8525a18891ffeb1454627039180fe48eaa464901418349a8d3a469e234f9193606500653019801a440cbf3399313f1f1f0c9b0328019801a7e0d223c350e32187003b0c1d3e84004525a2d1d1ffeb12e453b029dc1f1685564649014181a049a4534810faf62590a7f3cbb1e1607db2292d1ffe8c92028309c2c2fb61a05345919b016b70f530719311e853f017a8563cc46c74fc301c180c9f7a61e00e7207b9311687ffa164988acc43c7c7c2f58180c18e2080084084ba2820f846bc100114968fff442b8214c62028c920529814b00a5c0a5f03f903b781fbc5e4a0800b0fe076184088525a3269193e8c9b03280347c1a740cc306a103ebc61e287f242831a4d8f0d0f9e8200239e81d960f7a0ef723e4d1a3e88570429951c864d2327d19360650068f8330c1a84786a1ef4c35214968a072f970526451b932f860b018282f842d1d18768c3a4d26816e8605439e81d960fcb07e981fb13bdc8f934c938fa28bcc8fff82d221b080e0804aa45c38c7a97a52fdf89f484aa97ad8c3056102380e0b48b0891848a16b861762f5a6153094a05ed825f11b1c86c846c9235381aa60d5606be037b81be607000ce002fc9187e9033061505f482932311961008d4e06b98377c1bdc097e4364236491aa60d5606f981c00187eaff206150319d27d28a420ca2259b910fa087e08cd05a444bf236391b248d4e06ab0377c0e00bf2e0a4c8c4646090181818ce8c2a0291065051a9c0d8e12fd0400440122d1d0b488622462323ffd604688570429810211934864e464fa32890ca48c9b064f0194019460ca6068f81a500d140cc306a1034481a4e12dc152082b6839c42db8581222b4c0aa80aa705550c0c91be48df343540354c1b0c0dca0364037fc12fc897f4984075a86062093c181b816e109548b8b05d1020e808340b5b5388a300c0c0c057005bea319d0bd00c7b02b40314d17a63c0e181e0c3f460d02bc911743cfa25cc3e7a100485a444b3825983ace05b84411225fd151e0d8f4354037985f763e7a401e3ffe100485a447ffa16705f942ff517a50bf7d5f742fd0460903cf95fee896704b3016e1094c2ffd1388a37f51bfc8d4e035401a981b960da203740376c1bcc082242b706408151e08ab0573abeec171485ec165d05264623230a813ec0c6745199a7697f9257c44bf43ffd15a40ad34ef3052642d2231191886afce061fa25f11854061606c7a319d0b7086a80519817b01bcc0e0a05c522b7c9a2c10011ffe99ec0d20011b111b4afbd422e0198108108c9b04178347c0aac85760b450a4b45038f2b82d223048094c13a8187f0a4b4529814b00a5c0a5f096e255341a7e86a2464d8329819760cc602362bd3846d42f68d23c292d140608ba08d905a446c7037f412fe8c43462122e1c893c3ffd1f1e858002c10be9d0a4c864c07e5251303f0414995ec88abe17d083edd5d541f825b6e0fca494d020090a4c85a4462325a5834d6967817af825f95c341d67049904d8c34e6131246bb235dd0d788d4e03540354c0d640d8a036b0374c1bf606b006f581ad80db42f730539abde41044896e44a702e7d759c200908e4881204250220d121c21da10048c4653748bda909680426042782bf5190e30ce100484724411210681106892210ff2f6107dbab84c3f04b6dc5c101f52253416780b4b1308821c048882c52db78585ae1b85818f928539a36c90db48d4e06a981a981af806bc2c190b7b4c8d058a5d1304004471a72ac38d023ba1ffe8cbb465ea326c0ca00660403704004525aba353872154d17972326c19760cea06798bc6914c4844c096e210210d40895b064f025cd2f148cef04e59d9a82002292d19dc0d3f096e0a8a914c4867a467b232780ca00ceb065e8bc69089808d202042256c12e689cb09ed0400446b222dc081084a004b9a27a84e9c238d1496862247ffa255c2a082edd577322cec167a2f0204b9a19a938728c9b028a028a9768c100114968b4744a10128035fe8b8e02e30bbb50a280a2a04e70272835f09d9a464d833bd19760c9e046b21938ca2c10011496954d05312102119e688b735ab0a4b552b8a8410a28a8aa168e897a425e273dd1284b9be11c68a4b4311228ec12ae15041746a12f10a280a2a03352326c0cc00cdb0671833b81a7e08ee42600314d08b404d0463e09f286efa5da0310414990b488c464535028cc5c528c67430a017c8187e86080b711dc33b210a4b47ffa24ac5d121d3a1156279a17e48c770be1052646fea37fd1a9c0d5306be01b68be9cba885d4e8a6a5d372e9b429322998229697da26f10d7646bda35380d580ddf0701838088d6c4cd808e0846208cb846ac8d6c377d1bc486f246a70354c0d580d7606bf0355cb0b470e42a9a73de253412a80b4905a44ecda2eec0bb4599a0b48ae6745dd817680b708ddf46f121bc91a9c0d530356035d81afc0d57172e24a6874fc1499188c852206170319d0c0c18820ca484ae06530349c5adc3048114e25b70c411c3a18cf2e5846efa37890de48d4e06a981ab01aec0d7e06ab8b9680ea096161f6f1437094d0ea297118b9501f6e94f61d451378074fa452c5c9a8e0346a7035d8b0644cd88d6c11c90a4c85240291171f823921499188cae3d45318291c148c0c67447f2181817bc4cbe08e485264623229cd0a340a36047f25d88633c11c90a4c8a632e53164804558574829321691188c862a0291017c1138e574608e485264623229cd14640a33325f06a646a924a881a9c0d5307dba37f41c0c46b62544b852100485a444bf225fd0964096325bd2e085c01052642d2224c8266c167804bf225fd29680c43462122e88985c2b5c4a689d960ad80ad703d504a885b6e2dec56f302009227813970a8922fc91bfaadb046a70380c2bea894e0ae0882283be23aa910b43e6a58ec3bba1dcc8e97442d0f4f96f38eee87c72216874f43a3910b43afa54f43a7e100485a446232b7345b768d4e06ef854491bfc87004354035581b0c06e806f58364812fe9d6a02e1017c109548606063b020dc107415d20a4c8c464ac602f781884951246efa37891a9c0d5306c7036c81afc0e0604bfa319d09900c874e910dfd16d9a1818621caf516d4c233ca7b4169117040b832abb05a446c7037a8aa84169122c885b8438022e7c1aac0d9212fd047246232b58d1f5c2a39450d8144014440a23028901c481cc6075c03d301eb81ebe0f67062f0b5c41ea4ad93161f0ee78525a3ffd26b2205d03a6224ac5b148b06042d2d6f8401216910f50ac950e5422fd91bbe86f046a701aa00dc00dfd06d3037f015768aba462122a28173c0822454f8213c109cada21ffe8b065adf0bdf04399abc8525a2d1d1ffe8ad314fa2785814be1d9e0d02878bc16b68a7e34a7080246232b48c5a3e05a446232b51d18bc0ee756a62139058548ddf43782b0201a9c06a806c701be01bde097e45fb22e7c2fa4b2680f248c120eb5257c4621cb1643ab41dcf0e4882fdd17ec95ca46fea37f91bfe870046a701aa01aa60d5606be0380c0d600d8606d101ad81b2419c00ae8011115a589d6a550d08024771ab499106c041a0455975882d2221d9398a640a12de080246232b43118cc2c590797aa8fd182408ab0621a20891bfa8dff4380235381aa60d5606ef837cc1b2406e209232c738525ab4111ece0f0e4ed0077c43b9e04dc55490e320525ab40109b81e0a1ea60a4b47ffab3d11ebe1df10ed00773c1d4c8f964495821695544292d1ffeace3439401d701d961df10ed00773c1d1c8ebe43b0224ac14140b06042d02b4d09fcb37859be84e403d52b0a964d2ccd82002238d14968fff44070222c1cc61df10ed00773c1c9c87364737a24ac160c085a0569a1ac8239231191ffeac9b565ea1440144607a60a310a8dd26b2074c565401128160c085a58b51df10ee78724417ee8bf642f402f8822c88dfd46ffa35381aa60d7c070181ad83380108e02222221d08640877591d04004525a3ffd12560a5b0a6f83a8c1d2491c64661a1940193e27df4b812c9559270ddf4ead235380f248dfd28ad1c914e5d87a885fb245911bfa8d4e0e6e8f8f8525a3ffd58ee892b05290295c14b60ea3074d03a491d2691c643302330919868c9b064f0194019be067212e0226390970134a58ea885a1d3f2aa81d3f0c9e0d250a4b47ffa38ec1cf6076607ad83dec1f9c0fd60797aa8fd0f08ac1303e5275a8089408a7078f23bcd0ea489b605050216812560b06153ca1ac823921499188c84e4158522c68163c0b1f02c802c881c760e3d073d839f40ecc0f5b07bd83f381fac062e02700ae2c0f94abd415fc83bcd586c958c0621a310957f68ddf46a701be02b1a2fda1004ac2a46efa696d1a9c0dcf037c037f417ec9596441d020dc571c48b11a9c0dfb160da354c1be60bf745fb245911bfc87004354035581b0c0d92550d05a44364037fc12fc8c4248be04efc1744186a0b488bf745fb22f9822c885b846ff22e08170606a80374155d84012377d34b68d4e06b5036380df00dfd04bf22fd92b2c89ab020d04428eaaa4bf49844292d1ffe8a0615eb2297814be04dc04db81e111e3c9f9f07d1a2b4c57cc2be803a9221695f0414991264ac8e1ad48d6f46a701ab01bbe0df620f10fff4583095dc33d81d9e0f1787675168c85a2464d9a4995910ae215e6c1a991aae8d4e035601be01bfa06f2275d0a4b42932ae9c0f088a27049e897010ca00cc303370338819ec0d42096e02989577207524499054dc576e3d0a1ffe8b064afd08e34525a18892a080a3c051e8260811dc8c534262279793888043202f403e8d4dda11121004852647ffa7e7c1f46a9f44583016000ea48fc344990aca40888888744370ae40104486a646aba35380d580dfd0379117c84012212c08c404704a2f0afa840121499570616921004852642d22ad9c0f949d540e5f82fd939ba8d4e0370037f439669d08455d22aed18848a6603782378d173c0a8a03540355810448da606fe0367c153e084f04270271809f8186a08008a4b429322d1d0858085a021501d4908108932064d21939193e86524a9b8326c193c0650065303d090cd40cea068f819c81986066e06a10349c3b3c2b3e03c22289c127a154d425d228f0095c04f40ab422d6d0c0813aa1ffe89870fcf813001f468ad30f0d216001f86ab290443a21dc20d80f1e5591a1a991aae8d4e035601be00de441e21ad486b646a70354c1bbe0dff22f9107c100504004493847190cc08cc3464d819400cd40c9f06930ac540f94a7df56211d540e5f872cd17ec8d4e39bb040045a3a76782ef2097a4db004bc8525aa8e455001da0154c225bc140c05264270075683b9e1c9105fba2fd90bd015ca46fea35381b140d9e03690380c138c108e13d4077c455480e9f4525a3ffd12562a7a157403d4d56bc100111c6880a0405821781c7c0716470da387921108cdf43382326c193c0d23066b07679514c292d0b488fff555403e391e048f1743db03af80e6c0f9307cb0289c127a2a784a8202c0c1e7a8f9246170aaec4b2a8c9b06738348c54508a3a1540979182002292d168e8a53096e270e42a9a1501469fa7219327c04ac064d86bfd08108ca705bb01130086820ca1ffe8b061168a2b4c7cf4292d0c448fff4627839181f348fa6475522b4c1256085a058322d18293213803ab41c9105fba2fd92b948dfe438021aa01aac0d8606c92a878401211c910c4086308850eee42d2225fd24aa55021a3ea7551a450b9f4f4f080242392223d523c1ed93be2085a1d35085a1f1f29f44bdf1d5a0ee78724417ee8bf642f4057291bfa8d4e07018423854982a68553283dc83b36a8c60f18878a14fa0f1787b90292d32761cf2152b8a969144e093d0f2f2a8a9099c25ce1e06a9f41e05122d188d0a4b4529814b025b8954d069fa1a8919360ca6065d83318c8e43ffd1c2c0ebe509fa2b4c3b04200908e485264449811e009c0736215a41e1a3c270472462322c780b200f2f46091fa38293226f4ecc411c9188c8510051181e4918244d421ffc075443a723a6c53e82230456925ef93ac8a4b93248b478525a2d1d144e1501550fa70e412b41c5842dd0b5b8525a5410127a0a2702710298909d4975c0cf50400446d265182364238d14968cbb0679998582002292d54068c9b0659832ec0cd40cf3046d225cd14c489ce0417089f8471a198019ce0cee047721168288e89c34c9d89ca1139425ce0a4c8a1a3b9729f3149705ca1537280a1fff0a2e11aea2b0c483c3ffd534c8ad205698a3d453b0865006910a775174c0f7303b103eb80f540e330739859ad0fb407d853ad0c3c540208c1c12f4a7fa09790d26069e29a48293213801f1e88e3429323ffd5346882307d52a6d1130e27c943280330c19c40d2206a101a90522c8b2609a202b080ac008ee4844070e11e569d9f51de03a7d12640b1314d52142885641e0910dc29aa074faa6501f568b0a0e5f8a3e852d811120a4c893205898a3e8222463842f901d9f18790802429321380525c0e9f54b201e0952dc082254ca03ead1f548b0a0e5f8a5b14bb43ff84e2a0c3c461d2767d0ba8060e0691a1a491a4c8d27464d832780ca00ca6065d8347c19640672034701a601986066e03290236908d89cab05f1813004b6276ea08e4a8fa0e59a1111110e8d4e021c021f133e435492ed660c20a4c8a720533029a814dc19c053a786a606bf4238d0a4c862247ffa261c4f9286500661834881a8406a4148b21648164c13440629a23b91f548c7b0489070e13b3e8d23464d832ec1a74046c4e55830e911640fab460d02c28397e28fa149ca35380dc00aba549902a7c110e8498516105a44623237b81c061ba34633a40649f44200915749368442590028293224c8521ea7c943280330c19c40d2206a101a903c34a9164561015801f549088058983cad0a1408a7099484a6811c4933739550a4b431123ffd5054280905a12a15061d41e091f54880245898a3e808888887421c0a40910960424043e05b0c55d4200908e4852644112a2c13060891f0537961586b521ad91a9c0d5303531cb782002292d0c448fff543e2200c1046042c042b0209c082828ae1464a767d0ba809720691a1a491a4c8c9b064f019401a3e0d3a0659019c80d30066e06a1030e9098028ce4f39821e916848a3e02c90134118f8314e14968ffe04cfaa0544d14354c35b4292d0c448fff461e234e91a768d3c4c70a326c193c0650032c0336c19c60d23069f834a81a4404c01408a2df50ac00bd205a12a050629c200922a811ca514e1d9f1408a30f10bd40d3b4bc10b7d831123ffd1a468d264be42326c0ca00ad2068f834e81a8c0d42061e230e9174c282a42c90314d183c060e0719820090a4c876207b981ea81f5c0e73074fa3cf91f568faa47c7a24c80a1008c602c3046142c2a208a100485a4453d029ec55bc100114968b47431123ffd50a61d9f061e234e91a768d3c469ea638519360c9e03280328c1934066006658336c1a1e0d130697834fc1a8e0d22033601021107e083e041e810800974a82f140e82d0916b6a826540486bb0db5410010c448ffe07ffa348d0d248d264693a5f2119360c9e0328032981a3e0d3a06a3019980ce406980661819b81a840652061e230e9081085d404b9020f8107a282f05a12a0a818fa04c005f189a28471a3ffd16740b2609a225f6831123ffd1684a809248f0a4b45a3a130028a2a5ed452702e484f2c8ada15e50a4b45a3a3ff81694093f0260051454bda8a3f17c70c7f0f39828fc4d1c2d1d3b3e0b5b461e225681a7a9a7c09750ad33cc70a4b428b02f5831c4238936c2277e08008d3a469ea326c19460c9a0336025e9097889433b11040045a3a18891ffe895a025602d6d1a468d264693a326c0ca00ca60342034c81a740d060329030f11578040842500106010560c0a42c9031a8565410a8d53c2d1d0c448d23069fa70d831123ffd19348c9f464d8194019e6068c068f834e81a840c3c461da180818a6a35c063e8b4286930767ce26c2d1d4f7a1b6e118386d6812f48b5b449e8348d19366c863b3e8d234349234991a4e8c9b064f01940194c0cbb03460347c0d1c0cc306a10194811b4846c5390896c4ee5417592d246640525c200913f489fb421304b68451848887b9a782823921be11bec8d4e0356035f01ade12e311fd08e3506288da937e8a4b8525a18891ffe8d3a469e29c0d4dee8c9b0328028fc147c0d1b069f834880b34272918a70a4b47ffa32493a3c1630621438cd3bcc35a91ade8d4e03560377c1c060df6136f92e6829321f681ce60f9e4777294d04dbe27654533829ac14de0a72080ca66b41c0c8e0746a981ab01aa40d7f3aef1d7013af235381ad406f80ebba5b14973435f01c061d774d4e12e683560df685312553419e68cf6464d819400cc00cbd32390a4b44db272882932380d1c0e8d4e0356036c81afe19c014e70622538da648c174e0c3b461e29cdc18360c060629a34fd1a848c9b0328032ec193e6472168e862243302330d198c8c9b0328032981a740d260351030ed18788c064e1d0b2716850a4b451da6e58293228cc181c278a0a4c893211b70a4b43112145814560c5342ca258e85a3a95dc3246270b05ada301c61e434f94e248ca6197f1cab38e90526432602f0861fc301c18a68c1b16b70b4745d582e9c5adc292d0a04050403d224b1c79b4292d1ffe8d3c537ba194012544c521476266e5332834f1238c0650262908e34525a34e91a788c9b03280198019ec11c622bb17e54cdd1e461ad7083a095526d5536f9a6c8239231191916049214950a624aa6833d9265c73ee1004884a12fb05a445dba6d186b5235bd1a9c06ac06fb0377c1c06101902d2217e917ee85cc05de85b8934c05268525a16911ffc096f132ca136809b809b703b101f680fb00f7303d503eb81ce60e3307cf23ec90f048f1a45ef821cc4d368be705f309a2c4d4e268c0f2c222191ad48d6b46a701aa01b8e0ddf06e502af40b708b7f159d05a446232269c4d26269d05fba8d90132e944802e0170a8293229acd3cc14994d2605fa4533829ac14de0a720cd68444837c237d91a9c06ac0353035f01ade75de4cbc149a0a4c8a6a33cf06224335219b119360ca3069f834f418788c3b460f0184018a6860236590d7c11fd0622465da32fd19360ca6069f834f818788c3b460f0184018a6860234590b474311230f118768c070603030780c206dca0ca0349a168e86604661a326c0ca00d3a0693264d8533829ac14de0a720cd688868525a98a914b6991608008b474445038381ca607320735039f00e8898ee18788c3b4603818405adc12f12ef2095a16b70b9616b7040045a3a3ecc1c640faf03eb03dc81d860e7207a9847190cc08cc343312326c0ca00ca30335033f8193e0d260ecf025e90978a5c905ada94acd87c292d4be08a0b050501ea81f5c0e730719814991ffc076203ed01f601ee60f9e474fa3ed91f6484e003262566823921499188c8a6305218148811fc8d7c46bfa35380d5806d00703813c1181c319e0a4c85a447ff02da81c840e8207eda3f7d0c9804e04ab508e34311297d47ffc97e0471c18204f3419801996091a11dd0598059912838293229c80c98898e1ee40faf4bd11cf23cbd0400464d0338c081084ac13450f5307390292d4b888a53029601f583ab00fb3096e270e42a9a0d3f46a12350d1936065006518333c19fc0d260ecf025e909788e3205a3a71344b8e25c905ada94ac4a34100136bc2d1e0800978142501b0f83b103dcc1ffc25a51f650d260ecf1c4d86c5012d8d9cc289c531432ec0cd404bc5169097a8293229cd13c484fa138f070451b10e0a82002238d0c448fff4245023b91206089605a1210210c80045c0b350e324b43234438f50cb3065d971783eb0149947648c360326013812bec11c91af80d9e0369023f9138c69d21496866a066f833cc12e69e5e42670a628471a3ffd1a468d26464d819401a3e0cc30f028b42832803498ecf4311918ce860c06138c3f88a588db8ca1257a8719839cd2b7418584fe42d1d3276177a4691a34991a4e8c9b03280329819760cc30329191c87618948c4ab407aa03ed03eb81f3c8e9f529d21769066c238d149686224e26a72180ca00c534661833d8147e6d8e0a4c85a4462321798179c0c63031903a9d0bf48932050d189e829321691188c8bfe05ff83e9d1d568fbf450d083e00b1418820b4886a646aba35380d5806f80379016e117760bda17ef05a443ed03a7d419a8bbb02dc2377d1bc486f246a70354c0d580d6a06bf0355cebbc1001168e866c0681012f112f48b97020c0aaf82002292d168e862247ff03ffd489624e2440188e2449da04bc44bd220b812860418049f020ac11b48cbb465e232f5197c8c9b064f019401946065806690336c19c60cee067e034bc0cc80d2206810130016848aaf4f3982e5c3458854e45fd82ff017fa0c4b107622f8c120e8a4e04d18761c2584939449d28c9b0691a3bd8471a3ffd19760d1f46fd0cc34328034991dec10010c448fff5247a2e9817540bae1249010214990866046612330d19360c9e0328032ec1a3e068e0693011b116849d9e4459811701896166a168e8622525b2326c1a461d9e4d0682fec17f80bfd07b383f581fba0fa65075083101f8ea0eb1f7d08e34525a18891ffe8cb3065d833cc1a3e08da423626470168488b3045b81170113e89020531219000b34868e468f232780ca00674034901a7013841d9e4d06818481ece0fd607ee83e9941d482ee0ca48ca60693a3bd82002238d14968b47431123ffd48d80408464d21939193e8c9b064f019401976066a0679833dc19fc0d1f03470330c11b4846c44bd22d09122c08ee4481029890c80059a42bb02abd16f82a0e168ea3c1464d8346c1a462463025e2913012bc683a080088e3431123ffd19ac8cd74336264ec193c06500651819681a440cbe05a12236908d88916042181170113e859a4320198e921f0b4785a3a3ffd1674241045a502eb84848243b51e0a326c1934066011e3812f112f48b7c3b7f04004471a2d1d08108c9a43272327d19360c9e0328032ec0cd40cfe067e8330c11b4846c44bd2240c16f808ee4557a22d82a74100111c6880304a18150012f4866a466b219b147d08c9b064f0328c0cc00cfc032a032f80a9ca3670d07846c820028f4d10060fb302002238d1496862251f8a2ea83b3c8d2343492349919360c9e0328032ec0cd40cf303460334c198608da44170240c12e688ee42ca28da418de298a08008b474d1628f7d172e23e804bd21060105c77060800866c466d2328c194c0cbe068182369105e2abe11c684bc4c7b066f00cd8993b0651865b5197c046c424506714cd348ef0477a0fb305a3a2d6d46f4a36d44af0326c097899bc064d033590cd88c9e065181968197c8dc208008cbb033505d8c23643eccecf4348d1a4c8d27464d81940194c0cb3065d8330c0ca48dc208008b47431123ffd4716893603b60201808080b4f05a985c3d1dbc866a466b2335d0cd88cda45d78326c193c065006518329819f80d3f033e034881a7a0d030541830f118768aaf42a72183815d60c5346358b4287d988d547db4238d1ffe866a466ba19b1193606500651819801a440cbe05a12236908d888962557040045a3a102119348c9b0335033dc19fc04bc45cb99158471a2369323869220cd40cf7067f08b5425e4292d14786d8a11c689030241083286cba1b311a9c06a80353035f01ad675de25f4292e11c68a4b43112314d0b288c7e04830a62820022d1d175e2327519508d1012f484bc45bd8250c18788d3a469ea326c19460c9a06811b5c8471a292d0c448fff43352335919ae866c464d832780ca00ca3069f8346819ec0d22069e830f1187686020629a31f418fc0b424531224182ca42d1d16f80b7a36490b474db708c1c0978a30f118ea257845aa8b5b4c928cf7820022d1d45e00408464d2194919360ca6067b834e81a4e0a83061da6c385adc2d1d19fc8d02464d8328c1a460d3d0d818b5b8471a292d0c448fff43352335d0cd89b2c464d8194019461b56468d833d81a7a0c47061e2719c0c6c0c6b053122d090918166a168ea2e804bd219b136588ca305cb034f461dc1001168e84a0020c02abd172e0b5b4691a1a4919360c9e0699034e819fa0c3c461da153918148aeb38f30400440182118c8ac76d82004292d0a4c8b474311288c1191c064c0537814e014e422bd42d602d6817f4062607430169816a407f24505a0ed87d781001168ea24f112e88a9114ec0a7707150399c1cd407a607bd03dec1efe0f8707b7a155920328ad7068126d2419460e9a465f1a409150239e81d961e713bdd040045a3a8a690e50080605a7a12c82002238d168e9f1311432100811ce0e8b45d78873843b48cfe46812340d19360ca306530348c1a7a0cda361108e34525a18891ffe9e711042878fc168c85a25138a2ebc44e09da550de2873919360650048302c9c1a7e0cf625490fda44c7040045a3a2ebc3e2e21da4204233f91a068c9b06530348c19b4166416b7075647b581c980e8c0fdf07f31b738525a282c35d487ec07c583a2c1dbc0f6b039301d181fb40fdf07f3078fcdb9c292d44908a0b03f603e2c1d160ede3c77040045a3a88fd14ec0a7707bd03e2d0aac8baf2fdd223c473d03b2cf31c100144682237439402019096478ed1cf6220b1d170b4745a785f6c1d1678ee080088e34525a866d080c080e04450222c11d60e0f0731839ec1cfc0e7f074303a1c080408e710d6039394148052650fa21ce9442822104bed877bc745c292d13fe0a0b10d88e8b82932882c1d168a1a0ecd873a829322d1d0c448fff45d786db82fdc04e005a3216890b2421c2073ba87d416b68d2346932326c0ca00d3a06a10491c61dc2e2cc4bc292d168e8fff4737a83341d168a0b05d78873836dc0b4642d12876919fc8d024681a7b6419360ca306530348c1a7e0d3d066d02d6d439e493a168e8ab242ac22a0d19ee867c464d832781a460cd605ada2e5c25e42d1d1ffea1bc432803488168ca1b9061e234f51946066c06811da285a3a18891ffe9d9902cc1b728bb48c4285a3a335c0d00768a168e862245bd031ac15648594467fa327868d4292d14040a06072fa85743974292d168e8a0a046d232ed197c8c9b06518348c0cd80d020ecf025e909788ab242ac22df0f4bc10010a4c8b4747ffa85c114ec0a770715039a80f4c0f7a07bd83df81efe0f8607c38155919fc868046812326c0ca00ca30330034fc1a440d3d0f0d04b70168c85a2492703dbd3fa80f8b4f0981ee91eee84e01066883ad1d3489ff256b04004525a2d1d42308e16072981d701d96076603b403b480ed80eda040302d3c4258a13f4505085007474200908e4852642c503048114e12a20621a37f51bfc8e0246a701aa00d580d7c06e5836880dd00d7b08a58237908c008c60461823f90adc0822451905920573477c476343ffd2e38866a466ba19b1193606500651819801a7e0d22065f0786825b80b4642d124abc0ec0a0cd1d1d0a4b476f2282c175e171c43352335919ae8cda464d832780ca00ca60330034fc0cf80d2206818786815062aca1496852642d2231191ffea0ee42fe02ff817fe06300631039281d1407ea07ee0798c3c7e208507d3a3aad09c020f8107d03f9919240a0b0f3887c4c168ca0f10b450526450d0c3f86fea37fd1a9c0d530353035f00d6c75de08008fe645d79f1987d9a0b3906b20e1906488e385859dcf829322848142c0f4743cd222dc12b61cfb4d6804f8820022ebc18789b2c069d234f519360ca3064d034083c9c102208008baf061e26cb009788d3d44230328c1a0415620a4c84e0056ba05185f184d283300344c417c23ba1aa637fe1206165208008c9a06898102108b80a9715e50fff445b1ca98f2a052682002238d08d888da47df2773d16161d801f8f04724525a14993c7c07f447d78798c0fac205a447e8399809c0208503a62828d0a5c81a208008a4b504403dad14160baf0f3887c4c35881f17077fa1021411e8cfe4681a326c194c0d23066d07124b9ac10010ab08ab2442307bc1097899051a47205d1eaf0c434eaa8c428525a3ffd14141e710f89881a0168c85a2495a881d93d228c9b033507a7135a2673e08009e0402042673d255e8c9b065e232f91a460c9e0651876780cf8066c3c250a4b4529814b025b89c39069fa350919360650067f03498f4e41499119e0a1a40910a4b429327c95400689ff029702808141404e0409b1dc33c910e42074106278c5148030408e8e8207de23a9d0b14537e4084a044073b200d8ee801ce0ef8c3ffd1d3c8750474b2791035dea02b0f02080583b3c2035454b8807c2ac410011ffe84084aed23269193e8c9b03280347c1a84803a404686604661a326c0ca00cfe06930767900cc3ffd402c1d9e100ca33f90d008c9b0328034fc1a44803e168e9d990efa0ab287ffa348d1a4c8c9b03280347c1a840b464fea05a28ef88faa8293238f41cfa0fcf07dd21d491e84858a049915378200211c9188c8ffe07ffa79c43e261fce440187a4519360cbb03350337c19fc068c069707a710d248d26464f0194019fa0cc306a104b70168c85a24ce782c8c23641fd40fac22c881f469fb30fcf857f012f4878442a702eb80aac8416099602f5c3eb6165211c6862247ffa166016644aaa0c68314e0800852647ffa781008109f9c45d7076791a468d26464d819401976066a067b833f81a8412dc05a32673c16460a8302ab2211812e684e00fac211c90a4c8c4642c802c881f468fba43a9228680b141f9f03c2224f41e5e8c1204538310d0ae48dfe435406e885ef82fdd2bce69ee168e8fff43fb2794d0ca0066e0671034181a840abc096e02d190b449f73467f234091a0692b5064d8328c194c0d23065f033680978897a44af02d6d127e11b207d701f600a4c9f510faa07dd81d3c9df11f3f1dc30f24076b4749410010a4c8b4742ac22ac90a980a970423012f10cd4866c4ed58326c19460d0f0691832f815b40b5b45be02de80b781f4702701f588471a1208120c263a0a4c87d80fa887d351cec8e4f4f2a0738871b21c611c249cc43ba105264fa483a793bde3e7e3b861e481d3f04724525a31190b200b2207d1a3ee91f86875247f523f9d0b0c07f847f5a3fc91fe687fa47fb23fdd0ff88ffa47fd83ff11fdc8ffd05ef83fbd0f088c120797a54052a76978b451d898282002292d1ffe9f0247ed2324814160baf0f3882d190b449f130f8b87c3020447a451936066a067f1e4e864d2194919360ca60335033f81a4e7a7208009e534328035083da29ed90f78215611a468846320d0a4b4f7fa282c7db410011ffe9e710f4b078103d8c8c9b064d0348c1a7e04084ecf04b70168c9ee70b45040045a3a7b640ab0854c042302d6d09788b7a353f040045a3a7b453db2055842a60211816b684bc45bd019b119460d3d061e0fb685a3a33fd1a068c9e0653019f019b41759150704004559234091a068ca30653034f419b404bc4423049387db41001100485264335033dc19fc1e9c46932349d0ca00ca606a10194825b804084ce7820f03c248bae05d782a0c0fc0872603a301f511fbe075642ab21380126408460ee1825cd1044893c043782a38114c0444441da35ad0d50356e168e9d9e0ed2812f10ab08b9716b71e91464d819a819fc1e4e1f6d04004471a292d0c448fff43300348c1a7e1d9e096e02d190b449e7f047722c9c120c0c5343201e7782002238d14968622447301230302a8c6f0531270e419ec9de912f508e3448b887a82002347d1a448c9b0328032681a460cd703400767815649e5304bd21060204478ed3bca1dee468fa6494f17c24f4bc5c100119760684046d220a8563c2f7c10e61ab70d4e8bf7850d1dd082002335c0d0004bc4423055882002292d14160baf0559210604bd414991434776e0d500dca159f052645859e408525a28ece4942848ee7c78ecf09c3ebc3c2687d60f0b076783c5e1e354330278c8f02478693c4a8d3f453f8326c19fc2aca168e8d1f46912326c0ca00c9a0340066c015648a7e16b704004f0d234fd1a848c9b0328019a819ee0cfe064f878482044238d0c448fff496e17be869325f210ca057da15ae3e7a08008a4b45a3a2ac90ab0854c0423012f112ec852e05be02d6d2f902a0e166623ba08008b4743302330d193606500335033f8193e0d260204276781564855842a602118eeec15005adc2d6d0a8010220a4c88cf050d1d9b8471a18891ffe8b1b02c705a0820c019400d002aca13ac251a11c6862247ffa2c6c0b1c0fcb02d026c00ecf42d6d16f825da0a4c89320da48627825cc8ddf46f1235381aa60d6a06bf1d7782c5072443ab40bf64eca12e6858b1d398525a3ffd19241d9f453125474691c5ba03704355d208e75c211b49a46155f040044230210c155e9a4608d9040042682268d108621ea08d888da4421820b8204432ec19ee0cfe046d2646855942f7c356e6b2a0cd88cda465183298197c0d0334850b474335033f812f48b7c156511b23a73142c168f1d93168f0cbb067f1a4282c514f68e7e8b4785d5180e8ead0724417ec90674af295ca85d702ea85adc6d083aee8d6a46b7a35380d580ddf0701837d8973412b0204422e84f7c1be11be68d4e06a98377c0d9075aa08b808b6396b1adb10450484115d0c464607030f418ce85f20ba5080242392670025c604444443a6d3447f41a991aa48d4e06a981be01c0c4b9a24269c9a12ff0d4e245908024a3605a48842a67011af88d7e46bfa35381aa606ac037c037881c0e419e3a6e311a0bdc44560ed0076c0e1c971c8ea085a482d221a991aae9b3346a701ab00df00dfd037902fd918869d3f188505a44621a31093a368dc346a9837cc17ec8bf742e7176a84012484d12fe894b042788228623274ad1bbe8de246a70354c0df00dfd070302fd917ee8c434621231c888ac16913a108d4e0701874811bfe870046a9835581be606e224110c434621245183a36953f17ed05a4455da740455d4744c401420091bbe8de2490811f983802380923be8d56035601b881af647460b488c464621a73fc621416910dc00dfd055da2ae918868c4245c3017402dc41820181c45ae171c05c813dd0400446d211b108986516080084bc44bd2256c0940102219be8670464d8327819340660065e191c86f127258c6e420091b1c06e004bf22aed1574884f25db06a646aba35380d5806f2245906a606ef84591262c72aa08641112188c8fff42ce0724417ec8bf74ae5237f51bfc8d4e03540377c1c0606e806ed84b982ba00572463b0b2e82e10952829322868142c0e124c8e0710837c235380d4c72ee2ee6319e0df08df346a70354c1bbe0dc3395519b1081105ce0be90d6a03700200915768aba4545020891096221e116c11b225de200a166415e217ec916446fea1c011a9c0d5606de81b880b488aba492304be4173c154a173c2aea100485a444a581298964c354c1afc67021a9c0d7c3381095709a1113009cba473cd1cc53d83a443ffd24e22d1a14968622433d034ec36d6298a168e8d3f46a12326c0ca0066a0693071350978897a470f2256899c424fc4bd42d1d0c448fff463581808d814100111c68d3a469f2326c194c0c9a0330032fc11dc88da423622258974c2d1d0c44866a43362326c19460d23069f834f418a68c3c461da1808183e2d6e181430f212f4893f38a90b3602321444820022d1d12f484bc449f02568095870ee193e0cd70693025e9127e6ff20b488bf642fd22df82f8421a8b2ec1001168e897a425e224f8127e04ae04ad86c545adc2f9c4d7c53f4525c238d149688ea0489023983852851605312553419e68cf6464d819401a460cd737ff0a4b4e0e029890cf48cf6464f019401a660cd7069e025e91878893d38250a4b45130289c38228c9b0335034c81a74097a461e224fc605418891ffe8c9a06658336c19c60d23069f8605418a68b4242d1231ec16461bfa469ea328c0cd8097a449f83dc8168e9b2216b70622461da30f11834060e063e0307818360c030dc8225581ee40400440121499168e85a447ffa2d6d16e4093f05bd02ddc12f48cd6464f019500ce00d1a02ca22b0815a6098b44c1226780958091a4204222c810460832422506f143790849c049d81d691d6e84f245071ad887d706ecc37746ed2100485a4453d029ec14f80f6e47bb21ef115ce8b0a0dd50dcf8401211c90a4c8892072f26eb439841f60dd5c14990b488c46460103cd90f488a0e0d6b9b9387199ba98a2e8afc8dd1a35381e5685264dc9a283879f420090b488fff42ce01a981ba606ee06ef820890b708f8f42a803ea91f568b3705850afd836101b4012a4279a080088e345a3a12f119ac866c464f0328c0ca8065a0338034681a660cbe02ca23029157e0ac202b002d38127e098b44c1213491226043c023601021089c20ca3692406616b68c534693219406a142d1d1a3e9b0d1a450c7e18770a4b469d234f1193606500c0aa33d89a0c4d04477428f8258450a86d141280361e2d6e16f809430557a211820442d1d09789b2245cb17e78311219a90cd88c9b0651834fc1a7a0c53460d8c3b8437821f0411424f810cc6d161c068d4e06bb043d886cc25e91316934019ad0d7c48f0035f91afe8d530356037881c0e6cd21c0e4b9a08e48d7c08581a328539a35386d9441a897341a991aae8d4e035601be00de4106a17ef0b474335219b119360ca30691834f4349a2d6e18789a9e12f51b120801040045a3a32ec0cd418ff4d83011b111b4897a45ada210c105c0d27420423298329425e90978893e04af040882e50aaf864d819401a460cd7069e02d6d360612f2168e8d3a0c7fa2e5861dc2d0916b699251a3f0b4747ff1760864f06728d2205a48d7c830cc2be4232857d4238d1496866008ae018891a7e0d4a06410c5383280c9f8525a1de114143a8a147e314e0a44319e2e5419181df708e345a3a3ffd122c0b330236232fd194c0d3e0d26830e918788b8e184d080244198106827941b412cca27f2157a2b3a19364ee21c0c8d5308ea11ee881a0d2689750cee829323ffd0b04179642850794843982b5c17ee8df64356035bc222411c9188c8510028903d4917be0873056b8133134a82fde1a4699ea1a4d1aa6138f04724623221cc15ae0bf7437c237c91a9c06a806be0372833808b1e05910acf8539a26984c3410b02044290c47f41499188c8db306f9029cd19142fca187891b90cd9088646fb21ab06b7c417d313c0d5306f110678525a3ffd12560b47431123ffd10b419ec0d21a32f1197a8cbe465fa32780ca00ca30653034cc1a440d02069f02d1915648c3c463582de86054328c33642b5c10e62b3e0998901948c40d978d2c04f08d2d0e03823009fb837c237cd1a9c0d5306be01af098944d1837c44bf44be459e04bfc2d1d11b48cbb465f232fd19360ca306530348c1a040d3e05ada2e9c0ab085ca18770ddf46a7036384bfc36890d500d8f12ff0b0b286f13091be50fff45a321689301e1a49464d97ba85a3a188917f40bfb1875181f1fff0903113f0c0f17150d0246518cbe8d1c85b88d200156134142aca1ffe8cfe43402326c0ca00660069119cc86efa37891a9c0d53037c03818203217ea0a4c8d9e0369027f513fc8a0e138d04004471a2d1d1ffe8b5b4691a1a491a4c8d27464d832780ca00ca6065d833dc19fc0cfd06618194811b4846c4ce7a2b4c32340aaf4211010210a9c8896045b08ee87d98b5b85a3a17f01fb82d6e080088da4236220bc0844102233f03ffe0a4c85a4437c237c91a9c06a806cf0377c1b4405b844a783058b92c2b4c33d819b0467f21a011a048c9b03280328c0cc00d22065f19cc864d2327d19360650066199cf82932169114e419c046be235f91a9c0d5306cb81be01bc40f9e456b821cc17be19d1426622fdd0b80098307b981f682dc421cc17be266a1ffe8cbb068f863885a3420090d4c06ca06cd02089098454fa11c68a4b426e06638330623ba08e4852644970126047f4198119868c9b0328032ec19ee0cfe0c7fa327c11b4844c32a3089611dd040047ffa2b4cbf0c14991ad48d6e46a7035581c060db6325708e34525a18891ffe84bc4cc70335919ae866c4477232780ca00ca30679033d81a440cbe0531211b1145e891606378b4284db8137077e4238d149684bc466ba19b10ca00ca3067b032f814c4890211b508e34525a3ffd09b804bc466b2335d0cd88c9e03280328c1a340cf60691032f814c4846c428b024580b448b424569859482002238d14968b4747ffa63fd19360c9a033003528081088ee444b02369197a8cbe4c8a21940194605ca05c9834880cd80b42425e22c9c0a500c822573040047ffa10210a9805584557a2b4c541c1691178c85b84af786f4844b022dc20441b281b34580a327664fa1b3c06d204e309fa8525a1370127a57f20cd4866c464d8328c19340660065f191c8525a3ffd0a280b2604338907847f2319d0c280b360c8d101914e708fe443f092686a70d6a868fa60751936348e09c4274e1a748d3e464d8329819340660065f823692e7611b20800882f15070a4b42830282c3a442a0c557c100114968cbc465f2327819460668033603408097889774557a13700830251a09788c9b0cd50fff45698f8f8293228c81154279a08008a4b465d8333c0cd408da425e225dd105c638e08008a4b469fa35090d448c9b03280329819760ccf03350327c198c08da4236212f112ee882e0b9d813704a344abc2d143ffd1a7498241a79047049d990b084012377d0de48d4e0356035a81b1c0d5702222221d12fc92e412ff0d8e43642364d1a9c0d53035601ac81af80dbd070181ad80db40dc6080c81111110e8bf645fba4318211c427e0b4894b409dd816e120320bf742e102e0c12fe966a157706ac1b8d12ec0ac50d7606bf0381811b690190633a11800a4408fe451917da86efa1bc91a9c06ac28a705a4462321798179c2fce21d643961004856c05e184614088890ac104518910bf70156115648a7f073917ec8525a2d1d1ffe89ff052d0293c0a54050602810282c0a08185b05a321689164c05920c33815610b9418780c0aa326c1a640d3a06050c378293216911ffc088a07078398c1cfe0e834743839391cbe8e56439d224c80b0c152e0c13147d8311233f919fe8d02464d8327819460d3f0699834f418a68c0a304f04004471a2d1d0c448fff468fa1a411a448c9b064f019400cb00cdb067181a081a460caf0334019c01a140d330340034f0303a855842010201c11ce047405cb81728172604a2061ba2af010f40c0a42690164818d4098202b222628435c1a991aa48d5746a70354c0d5806f8070301bc8833c31f461bc16e1177a51da19360650069102d190b448b2602c91815820022d1d1a3e8d22464d81940193406802fc908e3431123ffd0cc00d3f2391052214e717f01fff0a960ab1062247ffa348d1a4c8c9b03280347c1a845ff60c448fff467f21a0119360650069f83488168c85a242c910fd820022d1d1ffe8a76053b83ddd0aac8680432803488168c928b0b4506224bd30fff820022d1d0a9805ca0204230ed19348c9b1a7517dd05ada2e9c0ab08ab242a6029fc204429f817562aca14fc5eb20a4c8ddf46f1235381aa60db206bf0452c539c380d1c0e8d4e0356035d81afe114b11bd0a4b479ba14183a54238d0c448fff4691a349919360650068f8330c1a840b4642d122c980b24472208008fff465d833f81a3e046c42ab22d190b4484220957a153919848c9e19fb0a4b431123ffd19240bab0559233f90d008d02464d8194019460d3f0691034f4168c85a2461da1648923c5e59160c05820ead0fff43e722c1c3a745e107c7c553420441499142409fa4a1b845f12ed01b4a2eb6292e1ffc066a0695825cd097889420bb10fff45830e9f864f0d2a85a3a34fd1a848c9b0328019a81a4c0b5b45d71748829322868621c1499188c8a1a221f05a44701a38191a9c0d53037c0378820e82fda2b844066170416e21ba68d4e1bfb0a4b4b9101d21140e3b8e108612f2166c0be7262f0b5b42ec2348d193634ae193c33ae144e262a0a40298a16f825ea0a4c8fff42ce0285818240c4346ff21aa01b4406e806ed8279922d4057445190b2e859b08fe84a1097a82c90578c4774238d168e8fff444fa2c9809000acb454122de816ec30f2080088e342260225c081088b311dd0b474b31897a87ffa4d703ea43ffd0e108b071c970dcf06fb8305c2ba4164831c45c64525c2908148c5c7e1bbe0e03211d04f244f3228384e3c292d140c0a0a0e9508fe44e3822a84f141001168e89362e1f0a0b05050756844f88da83280d3c8623231d818e42b8a14968c0605150638820022d1d093409731d5d06a80e050c6742dc251a070343538353411c90a4c8c46451b818e811fc8574446101ba12854237a0a4c8c4646be0380c229613134633a1af1148e0d53036d0a7383560e07855116ba8239222982dcc88c2047f210e8165412221a9c0ddf25eb0526446fa29b8237414991ffe859c054f811882a7c8be6059b82bf51866850804b504fc829324cb50dc0961d46a7029bc1bbe4daa0a4c8a172c3b06e046a70377c1c06101925eb133f1be50802494d04990b4bc381d0d5835fe08e486e04371235381aac0d7c06bd023f9114611ba12d60be62cc507a80293216911c5c0e6e07b703afc1f2e0f9b0775a1f21176e0a1705de966683de2200908e485a4453d029ec1c560f7642ae21b810dc48d4e06ab035f01af4114b0471211c111464706104486a646a9235381aa60d7606bf13138401214990b48881f020803a081d140e76472ba396d142e139e46bb235dd1af48d4e0354035581bbe160146c901510242684b20b71052646c72364925ae8d4e06ab024bc0d4c0d7c06bd160c86cf01b48138c13f21ffc3eca1b8c86ac1b2716651aed0c1e18a7129a0b710d4e0da5095e097915fc2cbd042844d9a35791aa61b3a0bac2d6e14968bd6028b04c682002238d088c0e56439621cb9127a58de0ef896392c570fff476f22c1c74743ffd0fd88b071d470fff47c5a2c1c74d420090838083a13cd0c464621a3109181c44a20cc08662464d8328c19be0cde2bf70efc449e87888af00f0e851389d382002238d1496888b0447039690e58872e472fa511d144e156a13a707904abca255c7a3c11c9188c8c6746198304c18f48b2b047f2230808dc8ade15f906e04371235381aac06a606be035e8229658320d4c8d5246a70354c1aec0d7e08a584708afc0c4689f485968401211c908e088e244610118811fc845010450dfd48b31336826109ae8401211c9111e0893023c130d8afd0b4784c104c484bd217204b9c32180c8815f21a844b720a4c850c04bfa451926b4364a1864319e1a9c377e23104066168e84ae02e3027b90c3884e609750dca43540df288c40dfd86a706e082900c5383bd224f43cc41df1127a1e6a08e48526448d81240539c10011ffe8e9a074703a8908108580064d243f05a34170827841691188c8c0f030310618671a326c66fc311918868c4248b221818190c0de24633a354c703420090a4c85a44ac6856591bfa8dfe4380238091a9c06a806ab01ab01b960dd306ef837b80d7006e806c9035ec12fe921345cf8258c084c084f02dc2303c094c05c40aae8567d126411c22b32856e42fa231190c880c8615fb0472457324e605714310d22c88c1206078377d1a9c06c206c7012a84bfc56191bfa870046a7035580d4c0ddf2ab305a446232310922c88c8602e70377d0de08d4e0354036381bde100b0be90a4b45a3a188917f40bfb05fe81e411e8e879a4787228ec0a000a2704f7213a919dc8c9b19d508e34525a1889193e865006618350811dc8c53428a028f4aa6c11c9188c8b1e02c80ae286c91308820023ffd0810903b432722cc827348c9e0ccd05f042e1097f83540d8f8525a3269193e8c9b0328033cc1a8453de0b4886c206c701be012fe8bf242e104aa89740df38401226c9109426be14968a27049e854904b9c20092a5c13bf46fea38091a9c06ac0353035eca93c20091bbe86f246a701ab01aec0d5702382238911864a360cd48cd6464d8327819ce0ceb027104ea864d8cf382042326c64d42bdc2ae430a8633c380d1c0c8d4e06a9837f41bc44efe0b488c434621245c5181e0e0342dc2353817440d8e24270be702f9096e82f8017c85f94292d12ae0a3b0525a289c127a097343352335d19360650069f833d825b8298a10048526462323ff829be0fe2039103d8c1fb609320a512324c192c0c674701a38191c0e8d4e06a981ab01aec0d5206bf93218401211c90a4c864c03d50533510c40863072103928126404e00441a35a90d6c8d4e06a98377c9c9c149928b613a70621224c80a4c85a44623252890bcc0bce05b18316c09c014b145f92279c0df08df346a70354c1af80dfb035e04c4830d4377d24528d4e2431052642d22311928b614a442f302f380f448bf24499037cd28fa8d530d7905264499048f898d43ff81f7a8bc21ddf0ffe072ba2f083a1414990b488ffe0a4822f080bb80bbe07f101c881ec60fdb290d052642d223ff81c340ee7077ba3bd81df40bbb02ed024c8247c16e21ffc1480077ba1780775c3ff8178405e20f99047242382238911860460045184a5447f420090b488d7646bd235381aac06a606c90484d12fe896604b392de850d0142879bc354c6f143add185c3b2a0a4c8a1a050b8efb8239231190a200a2326a70d7646a70dd3887d8ddf82d22311917fc0eab49d38c4386090c438501028ec531436381aae4b1e19b60ce3273304004429021582044149914e41150203308c6287b143f0a4d0a4b44ab828ec27b4149918640522285306e048b3132985ef028d8266414991864052204fda29cd0a30271a188c8ddf46f1244f11a9c0d5306fe8381818848c43430a110d82eb134c837421aa06bbc4bf015fa89fd454f84b68401211c90b488c4647ffa16700ad80bf645fba419c2808862a0643019100be0854405c101708281a082249f9a2cb9090c090f10770802423922a7c15fa88c70212023f9110e890a275508024239214990b488c464633a17d118e413e9063b02a780b9c13f3041124f4011fc849827c90802423922a280ae88833022a011090888848e11fd0d530db505a442d7031190c5405ec26c9080242932311927b40c6742f90174917e48426088385f08293231191ffe859c0315028dc166e0a73457ea2328525411c90a4c85a446232231c15fa891e049181248166c04284539a319d173e0c7717e50a8a04530ae382d2231092752310e10fe221e1c0c90d946a991d4867709f286232451817e48bde258508024471211c108a008c31045116417ed0fff438e22c08393415b02214303c0c2c16e210048dfd4701235380d5806a606be035ec22964c861004847244478112046fc22f048d413004cfc121822b41be11be68d4e06a98380c1bfe45c61ffe873c45818e4f8401216911ffe9246055da2ae90a880a8a02dc22e7817ec86f846f9a35381aa606a60701837fc10449171039e22c083a3435f11afe8d4e0356037f41c0e46b60b488abb455d22a7c153c120202dc22e0c5fbc2b5825ea4cd20b488abb455d21510983417d05f9435f1252a8d4e0231114c89850afc84530497446fc2c1c74f4338c848c35583804292d14140a0b050301d311ed6879246090229c188689e246ff21aa06d1417505adc2318186404704323235d91a9c382e0c1431ea14968a3e051f928885158a62864f067083540382863d4238d14968622428702878531424fc5adc43ec353438092302468215ac05a4455da2ae9150c4c1a165631ea0ca032f615ac4b820c448c6f0637098e840121b810dc48d4e06ab01a981af80d7a0921128e837021b891a9c0d56070181c008b8c4a8024ee1315100506140c8d10a60e01127f251d0cf614c5114b0921115b82d224c1497cc380c1be6419e0dd00ddb24b10b870b710ba20b7106a80d9912134966897f854f05b886e1a37191aa606ac06f98364c90f42f480c0418e225ce37ce185e05f20c8d0a2e0c710b0a055da200916144bba0dc08dc346a70354c1c060df325cd0abb492302a2841141591082c2a0a193632ee08b810221aa6370e1aa61b2217ee90fa17ed041a25bf0526424c021c82224150855dc2128411416e1129c208a1496862247ffa323c0c90314e08e48d8e46c9235381aac0d7c06bd0452c11fc88c208e1080242d222528094805b8425a082284012484d12fe896604a5882288860c67858912a285a3a3ff80d00069602ac2155916ec2eca168e862242d402d48629c33f91a048c9b065181980197c08e3446d211b11206091611dd08ee45938c5385dd817682dc44000411435484114314d0c80298a1aae90470353235491a9c0d5306fe838188b8c3789247c8d5306bf114b86110af28401235f11afc8d4e06a9835d81aa408e24453082286a70d7c87ffa2cc80b3008e3431123ffd164c059204772314d198c8ca60d451277023824909117e0d7c4893035381bfa45c61aec8d7b46a701ab01c060e0222e308e3431123ffd1a3e8690464d832780cc00d3f0685023b918a68b270ac5080242d22484d109e04b408b9055c845f09f2856b02a280ab89258457b856e862323ffd0b3845820a4c85a444df8484d12fe8bf644a712198525a1889141611bf45d7830ed18d60c7d18a705a4455d22aed0aa045ca08e484704471222fc88fc200908e48ddf46f121bc91a9c0d530356035d81afc0d57023822389114608a6047f222fc411431dc28e416911b1c06f8243d080246efa1bc91a9c06ac06bb036381aae08e244bfa20dc41142fdd17ec921344bfa1708173e16e210048d7606c7011c1084c052644df897e8499052686a70354c1aec06e006bf02ae92296084e08e10aba455da2fd917ee8b9e05c185b8840121be11be68d4e06a981a981af806bc06e191e384012377d1bc486f246a70354c0d580d760370035f81aae478e10048e0347032381d1a9c0d530356035d80dc00d5206bf82aed1044914b23ab0d4e0df1080246fea1c011c048d4e06ab01ab00d4c06e206bd90af820e08e2840121af01b86047044270aba837c237cd1a9c0d5306ef8380c1bfe451a11dc8b3318a708e34525a3ffd0928092a11dd08c211fd0c9b1a7f0a4b450582ebc15568c3c46812328c69ec1691173c2a8e0a4c8beb084702928539c13802934200908e484520451115482d2245e06234200908e48e0347032381d1a9c0d530356035d81aa40d7f231908024239237f51c048d4e035601a981af80d7b2319080242392377d1bc486f246a70354c0d580d7606bf0355c08e088e24411223088a3c3538701c208915142aee08c40a9f02382429c55d41ab008c442960a4c8524059b092682d22310d18848c0f224f0c4346212185018560c67460585b882a205b882d22311918868c4243030303c2210319e188c8606063b057488a28c4686a7035f08a5c169118868c42460791108571a2b9918e62cba14c48a3e11dd08024239211c111c488c204518229811fc882246bf2354c6a94380d224c8d4e0461035d8238411c90a4c8496049788fe822808fe888b8c46837c237cd1a9c0d530701837fc18868c424303112886232377d1bc48d4e06a981be01bfa0e0605f92310d18848606222b0c46437c237cd1a9c0d5306ef8380c1bfe443e0c28319e185616e208e48e034703a35380d580d7606bf9104845188fe823921be11be68d4e06a9835f00d7844121884911406430c6782d22310d18848c0b02e705b88621a443018e4319e0b488c43462122e08184e16e20a340afd46458a73847f2228c471418891ffe8d13069f82bb90b30314e1936347e1a9c35da0b488c4645ed017b8830c200908e48e034703a35380d580d6a06bf8221d088884242189080246fb242fd0d58042406b788878401211c90df08df346fb235381aa606ac0353035f00d780d6f219b080242392380d1c0c8e0746a70354c0d580d6a06bb035481afe088742222208910660436046da247c47f411c91186087c046da242c47f42fdd211c2fda08e486f846f9a37d91a9c0d530356035f00d780d6f046da221d0888890b043e08fe823008fe84112238908382aee10048833041b0238915768d7a46ab06e286bd847082392230c10f808db445108fe829323119212e85f20633a21fd18ee0a4314e705a442dc22e0c15768ab7458785528525a28ec12ae134a0b488c4645f302f9c0b7085ec18cf0a4b4513824f44c74200920e68d5306a90378820f08df64356035bc110e8444443e821b84114169117ee8bf645ed82f982dc411c90d6c0d7e0443a111110fc043811fd0a4b44db905282d222ef0176c16e20b488c4645fba2fd917b60bde02dc217c8633c11c90a4c86b606bf01b681be60887422222fdd08700993047f22488539c292d14760957133f04004471a3e1c0fd440de100485a4425202528801c1ab0379420091c068e0646a70354c1b1c0d5204bfa25f909480966104504004471a1e980f5c040844772327d0ca0330e08e485264623236391b1e86c846a701aa01aa60d7c06cd0380c0d9806b6036d0405420320a7345230291c11fc8c67421c02f78110689a609990526462321928192e319e08e48526462321468146c0a63047f2319d10fc0be71367080242d2225fd12fc84a404a50258c096405b8441121bc90d58355e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20655 24750 == pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20655 24750 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 20 1 [21, 22, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 11 (by decide)), ⟨(sz.scIncC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩, ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103)) (b8 : f 8 = false) (b39 : f 39 = false) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 78, 84, 136, 145, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b39 b42 b68 b72 b103
