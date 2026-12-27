import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030))))) (.fork (.fork (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832446984199) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 100615985488007) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 31337759301641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 14698143899) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112224777) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987412501)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702322458773)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 1499191)))) (.fork (.fork (leaf 34638307680279) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093)))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943860034904130) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 99135754527527676485877828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013063) (leaf 119310502125705)) (.fork (leaf 119311039013061) (.fork (leaf 128107668906181) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 119311039013001)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59929625469003)))))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 121510062301381) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364581849158054887438))) (.fork (leaf 131405666967751) (.fork (leaf 131405532717255) (leaf 113813078204559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 1761367))) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 135804250415303)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903761928345) (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555702301)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332689952801) (.fork (leaf 53332287299617) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309313731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 66528306044981) (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905641238745) (leaf 141303956185305)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 16846315739)))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304224768237) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 141304358985975))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 154751987681179281534091488) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227385) (leaf 4276537)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4342095) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4211031) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4211047)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4489729) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 15771762704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x376984a485fac14361feb0b0d8296c3bf62b210f0f82bbc3fe2177104144c5a61802318104a44f9a61a661e809734c29241142159b0af58346a54d30c01062e8f4843d6215eb044d87bec3fd60bdd05cd87eec117a0a490b9082a324f53169311c48324c112608630f718354a5b530801042e8356412b20add0f40886a611563ea98f5985aca5d531feb054388e224d530c5d050d8f4a42c361dfb05ee4f2a61002085d0f40834cc2d660b330f59876cc101608ab05b082b7418320cb89594c7fc42ee21f711f404f4a62d2609eb0bf58d5242bd61feb0f7182c1c150e0d5304318324a4c530a03056e4e8a612920a490b2487fc416e208289614c566c1491342991848302a485309490b49876243ee20b710662820a4154a086905e982f8a579308b91a6485ce247930b2517988584a5b930b330bd54d7263d5a25c98fa8826c2739316ad14e4c58c43d6131c98400879a43daa0c4b0b2582ccc19660d330505822e4799309a1043087a0269931e410f404932618ba0c2305ee8260c41931efb0af58301a5e930b3305154dd263e66088a93a4c5a6415322b4985ee85764108123498f2587c8c15660c6a9aa4c27ac2fd615eb0ff582c1c150e3e4991c48224a5c93238906494d92610821e5104144e92612a216f89524c568418c21e809124c217418960a4b059987ccc1a561fb30b8582b7414a20c430bbc4de2618d61ed51dc4c2acc3c952b898414830c47fa123898b2a85a4c3c66163306a9496264d0215fa9cc4c317417ba36f11f44486262bd6171a9f44c25242caa0c5d05ee8e82413f615fb0fe882fac3fd608b10b1d8296c16a208f91de848226129216550f42830c43e6a08290584832a43f1123098f9985c2a7a132cb104204b426129216550b8d87c6c2bd60beb042d830ec10520b150b7c498263ec60adc9d04c300418ba0899064c8f02610822c0985ee8d0261436161b0efd4e026180209490611856743d7216db0f6d8276c2bd60beb0ff5827ac1a36085b051d8246c1ab6089b0bbd8a3c410821fd11d784dbc62e3626f18af587bea75e308b10f588a5c416a21f510414826b42fe20bcd04504a3c6180209490b2a8308c2b3a09511848822c413621ec10b18830c4135a08290ba682c541551297184a48595411620b8505a887e5410512671844d826c274e30add1538c2ccc1a553271869982ccc3b653c718abc875e414860a509238cd7447b6138718600825243df615fb0efd857ac3fd6161b0b8d8566c14b60a1b1d584f6c6180209490b6d8276c2bb615eb0ff58306c13d6085b044d85e6c75630841052485924198221309e58c5b6c17712cb184f58d2c62bd616da9258c75e43e4628b18b858c2c63e661faa9058c762c1666098a9798c762c1666156a9398c300412921efb0afd877ec2bd61feb0b0d85c6c2b360a5b050d8ec4242630b7116884f8c618020c5d0acd8766c173615eb05f587fac13d6085b0f7d8246c1136084105ee822f461213fd184a48595410b60a3b1de8c20a43f2a098499e8c59243df615eb0acd4b7462bd60a3a9ae8c5b6c538239d18af58216a53a30949056c87f44177208b1132882d443df615fb0af587fac2b360a5b1a68c292449a317f104144e3467522085c9468c330c15b930d1860085c6c11363a810af587fac13d61efb05cd8276c4ca20a490b2482ee42d820b2104204c54664a2085c90a8c5b6c3d713e518b218248a5ca31763056e4d9462bb20bdc9328c317415061f0305ee4c9462c1a0a0d05da8b14616ea0adc9a28c20041a5608ab059987acc1616174b04d585eac2d66160d0f9187a043e821db505da82d042af216429cc8c217415ba087d0b098204c10ca1fa29b48c2ab47b0126918bd585c8a752317230f918330c10860adc9e48c2b6417712c918b8d8d2462bd609ea9248c217417fa0803056e4c246129209510ae0822c416e20c3104144ec4614921649042082dc412a22d11841482ea4116125118f24857b415252911840082174142216111d808311454c22ee10f40834cc116616b30599832cc3d660bf3040585d2c2f5616f304558d98462c21f2d048185c8c3e4625e10b1e825b42c1925e1842e82b7414fa1f39045c85e942e312ee1840082174142216111d808a9843d020d33045985acc16660cb30f598252c2e9617ab0b79822ac6cc21f2d048185c8c3e46242106218c58415ba0c7d043a8808262c31e4905498564c3b2609c89b30c7924167e1f1f04e44a9861002085d065a82ad4123e0d5f1a008808450c30b330ba54c18618022da10b2482e6c2f361feb060d8226c10f609b10560856325b430c01066087b04734309b11390856326343094904d887ac42ea217d1041449a86180230a1052482e6c2f361feb060d8226c10f61eb106908263261430c01049085c845e431eb104c689c8611363b218ff587eea56430c5d044182c0c17b93d21860085c6c2b361eb1049082922524309eb0bf5857ac3fd6171b0acd8296c74430a490b248c886129209b10f58822a4175208289210c5cb414861f229410c7ab418ea158c9010c7cb412060c0c97e0c300418ba24c10af5827ac10b61efb04208a7042f7225c1864185c0c17b929c186008252413b615db0ff58306c1136179b052485924124217f10458822a4105124c186008566c2db60a490bdc87ae42e060b211aa08210276830c090f6c829243d72179b16a0c306c2bb53541862e827ac143615eb0b0d85b6c3bf617b9064182f724c830c0104f582f6c14760841063c877643fa209849220c35443ee220410b244c10616ea0a0c9020c31742b361d9b0af582fac3df6091b05ee879d42b813d818600825243d6209b10418828c463030d510ba88fa06108208290bf589a063fd60a5a9d40c31742e36089b0af587fac3df609db0bdc87ae43efa0a8305ee4820618ba16930ac185e0c3df21e2e9d80c20043c921f8f062782d3c3d0209c904598e406196616f29480c317413d6081b050d857ac1836161b059d834ec3bf60ac505ee87cf4144934018400879241a660cf30f4087b7c1391) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85d05918248c19aa17fd056e834ac11560b330f5982dcc2d6622358b44826242f821e809a1ac200410ba17ab043582ccc19660d3306958232c3d020add0ad085ff43eea0a0c9eeac31742b3a09430fa687ab4762a15c10b6c82e1411fa0cfd044982c4c2cc616ed0412859b4194a1e089a6ac31741846159d104a826b42dba3f95055e87f0c11da0b1305c2833642fc523558600831742f720bb91d048226415fa09fd0420877ac17d61d7b04968347410fd2a55860085c6c113615eb0ff5827ac13b623249c2ac3174412a2695057e82ee27f2b0c010b2a831742dba0c991aa085ee4108209db0aed8b45412a21feb060d82af411361f07045885cd419252695860083174762a20950bdc82ee4113209fd0420824b43bd60beb0ebd4825618461edb168a82fac140e0b429d8ac317474120bdd0bdc8d2c43df52d15860085b6c3db609db0af582fac3fd609eb061d8226c10820951044c8ca92642b0c01062e85a4c71ca084104f5857ac2db61e07058385ee417723a090f8c832643dfa35490f898314c2cc52de585498782c3e1608eb0fdc8c79617261ec304824fb9615261d8d0fc682b2c2d960b33055985eac2dd62ff905914d3963b1a0b3305654e3961292169304a8822642f721edb193282fac17ca0815061d85be246cb0c010adc82264108209eb0ef5857ac17d6171b0b1d822c46ccb08f904c2499962f720bb90b6c8e82264cb0c010b6d8276c2bd61feb04f58216c113622a49832c2d7c3c221ee69fd2c27ac2fd60a1b0af587fac2c360b070543877ec53492da5924887db41a562f490fce4a69618ba16931aa488e2413c616e3064982f7410c60d529952cd4942ca922a584208d8e412a208b09a52c300418ba16930f518268c1a5e1f13058387c1c2bd60c1b04f58576c464b235904204f49610821e9905ee4d49617f20c3504584e49614ce1e1105ab4c4962bd60b069092cd8e411613e258b2a879141a8a16ce9312cb094136e0a1104f34c8962caa0ce504b2822da584b09110f088599a484b0a931c12c28ac504b0b331fc24c0963c920a93060e8d0125f8b1eb304f94df1615b2084093e2c2fac18753bc58afc827543b0933c5859988112478b08e1050087d825b8b1655066c87654177221450ac24c716152608eb17624fb1615262ec58f8e82e4a6d8b0801042e85ff418060add0695822ac16661eb3053985acc1662173105208fd163d421e8097a2c23ac15d60b330659829cc116636f90b984f5167c8a085c96a2c57342e45354584008792413a215d11d3c4c516648a0a9290a2cd2c414753e458ee682c8c2f7a1fdd056e4e91615262a458b918c9162d860b929122c25242caa1769045485922488b1e490fce878a4131130458ec282eba408b0a931fc2c23ac17252f85846087a026f0b0c0104a482eec10f615eb060d827ac10b6179b1a6882102730b0c0104a48567413d6085b05ad85bec108208290b90857d43dea1e9d04344b2161a6608b30b5982ccc19661eb30bd582bac115620589b82c55b417fd27058400834cc11d61e81102c82f046ff12d058b8e82c74680925058600829d4198231058ac68592410f60c1b0bcd4d8166cb208b29302c2eec692208409502c21742cca1f6d1e02c784c147a16429a02c2724480b0b9304f987acc3dd530059e6482002400b09c91ffcce4042e552ff98f6182e4a6ff30b31053587acc2ae52bf98f5987bac172523f98f2482a4c19e608eb12fcc8ee4139139f9840085a842f421e8090fcc934410813ef98f3d8e7446c7136f9840082e8415421e80957cc35a42ed20828917cc32cc15d60b92967cc7b4c172534f9861d82fac3db538f9851582ccc1a5624991a3c4fde61966177297bcc276c177137798b2a82bb411d22b7993508c36266f30a2b04958f5e616660ab30695823ac18d6205894bcc5dc42c91317985d48292242f30c010bdc82ee415321ed904204e9e6139215910f404c9e656b21654913cc3004102209e104204d1e610ba1e2b0495832cc15660a0b0635822e419721f230b91829f467731e3d056e48ee6193a0b929edcc55cc75712db98400879241a56172b045582ccc19661eb3053985bcc2d663ab98b9887cc43b221791138c4f2e61002085d0699834ac11d620590435832cc14160cb9045c8206418321e8105ac82b7246732499102c4f4e618861f78969cc27243ce20988929cc75b4131139398420820c43dea0a2c909cc7a047c7315f10eb687a226c73094917ec85952747309490b2a89f6410621ef50516855ec3af615eb05f585c6c18b63d8117ecc2da43ed2082893ecc3004129216551d6c8f60416d21f6918b4820a410b60a5b0af587fac3cf617eb066689b6614ea08409d6cc30042e361f1b0af582fac13d6097b04208e36614ea0d5106664c366180229211830821025eb30c010b2a833042d822b598efc820d413f12359844c85ee27ab31f230b918310c4ab3085d054982b0c3d862159856e8f9661726172b1b2cc32cc15d526598f24829a42cd209c8992cc33cc2de609f30599832cc3d6617ab0b9587bac40b3085d054987c8c2e460c431dccc2b74573308c305c94ce6612da1f9c91ccc788440413d99850a87fa473321ed492ccc2aa41051399986258592c16660cb306958282c49321738934cc8c6410d53a9985998312a55332a7106254ca6616661f330f0585c2c10f21578924cc21743ffa2628944cc59542f721db90f22858e25e331f3304e54dc6617821e80938cc27242da21e80958ccbd241a5533198ae48787246330cb305b54f46646121f78968ccf8642ca935198659878aa4a3317390fe0832e25233165505a285d142f313e19858a857e25c3316550ba285ee24c330b330f8585c125433158d190cc57ac1775221986008252418ba16930f518268c2b461fff06778587c77d20a4915948592277d30c010b2a8566c3b361f9b0af582fac2c3609eb0b9d8221c108217130fb8828d42c4926e99e748566c2bd61efb159087dfa79d30c010524859246ed208410fb8831bc15de3a2917b4c96245641) (ReplayFast.packedGroup 6 0x2ea3991182b9a6d471d6d069b49a8e17ba238904f18224a65470951042048a8e6bfa0b929e51c7ab46ef12ca3924889264159d24a38600831745042158d04c682f7414ea1df5042049c8e13c60bdc9d91c926477860d2b0b95822ac16660cb30f59829cc2de616b319e14848e1aa6238905718224a6c470c5d05ee8ec5464861efa9911c25242d2617e5040a8213c12be24c31b5682b641772214504c24bf0e180617fd056e49f0e17d6097a9de1c9264435239f899e1cd90c2e6123c3924c8353a7b873ac3042e4b70e49220803069585cac16660cb304d585eac15d631450b2182c8a758709ab0bd582c8c3fba16429e61c26ac2c852cc386a985b8c112524c3844d8f10c54aa1feb0aec8bde27e870c5d042d8296c610615eb0ff585b6c2bf617b905dc832646ca1254384b48b5142f560b330699833cc73f236439aa287cc24c871f5110924e90e10b630831921c57ac15b23cb09e21c31742e36089b0af587fac3df609db19c182f727f07085506a94be0e2bd60c1b064387c1c7c912b838f8e8a83267070c990bdc48e0e7a8a17229ec1c7b0c132a0b049ac1c25243ea20b5104df82a7c10512183843f87a7c2d7e093f1341cd8e46b913a838f56826c255071e49168282a4a45071e3f0b9f8227c510534838f5f855fc2b3e28839b1c8da4261070c01042d8296c2bd61feb0b6d85fac46492b03947682bb42e6e16310edb4b40e14d216690f348d00416661db30ba58358410192e039f6e8bdf44bfa0c1d110188b745805220384618f00e2e3a30249601c217415263bfd13fe8956415ba0b2b0f9982eac6ffb1ed30ae149ff610862eac9dfec2a4c3f0a1ed30ae182e4c175635fd8f99833aa4bfb085d15de893f4617a0b33067982b2c1a5626590ec682b743f3a08430ada858ac5e320a4c927ec2a4c118624250fce890144cb13f7d8462857125efb0c0104a485954427a2bbd1cde876f415863a09147685ee46a8216db0f6d8276c108215eb05f587fac12a2085b05ed8321c18761ebb114e821fc3d3e09af11c48d8e418620829058a87cd4150a16f895dec5eac18d60b330559833cc125626590fce4e6f610ba30bd0599833cc15960d2b132c8763415ba1f9d0421858ac3e6609cb0526820f43e461f851dae4c2f610ba1ecb051587e742daa26590b7987bcc19660ab30b9585b2c15ba1d8d042182934107a1f22909ec300410ba0a93060e8ed743f0a1ec312ac8fb94172630250421823ac19d616eb0f4a82ccc3e660ab30bd987b2c2f56088b068587c8c3f72083d0f028593418b20c5105dc831047a113edd90768817466ba2cdd0fce8d374183a22dd8bd58f376166623f8966ecca7476b934dd8fce8307447f20b3305558ed743f0a0b230b918210c1a053b5d8fdf858c42b5d335d96ae87e74183a2e5c96aec21741456092b059982acc1a560c6b142e82b725cbb1e49042e82a4c47f20b330bd58a17415ba172b065985bcc15d625f8942ec300c10860922902ec300410ba1dbd052e8e8242f7235410b6d87b6c108215eb05f58310412a2085b05ed8321c18762f1d05998fc743f3a2a9d858e89092653b1f8515d648a76129216550b49858c42d5a09b1061a85be4102a0a789f8ec307447f12f1d8400825242caa0a930b4985ecc1296174b0f65828ac2f561f9d060e8314457da0b93181282bac2dd616a9065982acc116616cb0f408763459da1fb50b2687e0c17f2327905f282c5414f23bad04144afb610021e4904a4859542d260cd3064e827242de61ef3065982acc116616cb0f408763459da1fb50b2687e0c60d92ced8bfe87dd41246084d0ffa4a3b6127e16310b57483b6180209490b2a82a4c2d2616d5132c833cc13e60b330f5985eac3dd60b231c4687e0c3b7a0b931d048334c2f7235410b6d87b6c108215eb05f58254417b60c87061d8c1b617f2327905f285c5414f20d531dd6c58c410fd2bad851589094166609950f0587c2c3f720b049cd6c59542e6a363905898fab6624a085a9756c300c3e4536ad8bbf8cab24d5b16d5132c8c5342e4532ad86008317471ea38e5190a821043cda09eb0ef585fac2bd60beb0ff585b6c2d760b7b0f0382c1c15761d7b052d859ec150e17b905dc8999474121f19064c8316415fa09d90ede87bf413fa1e0f17e6890b61a5a172d055887ac43ea20a9f1b1c4bf3612921655068e8f734659a0b1f1ce68237a7b9b09490b2a8297c14fe39cd91c48d8e411621f5105a882be4171a08290f9a87ea4125932cd946687d44156208b105568d8e41a3a1e9e9466c25242caa169305c689444429a1793062985c543c6636390f9a829543f52092d1ca6c34743f7d294d859982dca629b2dc9067948536771a1ecd1bc687b943b8e1f97054f89134449b1f1d1e26c90943f3a089d1812491361846159d0634879a43d620ab70576826b26f1b23890b3182c4a771b09490b498cc346b1a1dc71a8682c9a6b1b169304cf8ac345d1a0cd306a98ca343d3d2e8d842e8a834491a0add11468ca36123a38549146c26bc2d7e1f85042182c8a491b3e5905494e23610ba16d5132c82c8c2e4616f30fee832cc2e560adc9586cbfd47c19330d84a485a4c3f2e08d71a86c354c6c723855045885a74421b0b5104144f83615260b93110687bac5f8a26589506c2a4c504a17aa9106c2a4c17260ceb0f9982eac79ea091d0fc289a5457ea16be97fac5a4c19a61ec304578354a57eb1e49054982e4c11d60ceb0b7582ccc3e660ab305158222c17560d0b0fce8f3d43f7230250ed4856a43c093cf58b49822bc2b860cd306a94e3d6180209490b2a831742d260bed0bf687fb412a60ca70f6b82c3c13be16ff0be48214c2ca623550b6d87b6c13b615db168a857ac17d61feb060d87e0c13d61e9b05ed828ec3e761dbb0abd87dec2c0e0d07048d830ec120e177b067d87c1c10820c4104a882264156208b10696831a42e6a0bd5061a823a42df21fb7053c8f754412a34d50b6e85f747f2a0abd0b5e85ab43cda0b130ae085cfc2ce234351a9a87d0c125a0c6d05fa4d4d61002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9490ac68e68417761fbb05a8857ac3fd6085b044d8da6e1052269b851887ac2753708010f248ef0c40a61f3119a987e444e31249b8ad48792271371f3106958c26e16660a72904dc21741abe36611ffc82b724e372ceb1ee14ec6e2d2609eb0bf5857ac3fd6083b0bed82a1c14f20d5306a1857e2423716fd05ee4f86e18aa0d52970dc2a4c17261643047582ccc1355321b8f9185eac18d60b3305598792c541a16950f6a8585447f13feb8b498321c130e376293f5c30042caa0c35069a8fd4c10b60a5b0af587fac107617eb1d754c7ae4f8a1f1a90f5c21746ed60cb90f1e885aa4dd70c950f6a4ebae108208d105fc4cbae2ada0a169175c32b415193ceb8af58d24a59d72cf905494d3ae78960cf29275c5eac10d60b330659834cc141608cb1cb54ddae10ba080b0bd58adae11720a7d0b9148dae10ba26591356833cc14fa394a9cb5ce84c4cd608b898b5c2c541051216b842e82b74551639cb0695499ae1002085d0f0c82cf447321e809e35c25242caa0c31042a820a4162a1f349835c58ac7e66092a9fd5c5954168a08e90fa887ab46b9216cd11d5c9f0c3e353dab8b06828343c421f410f404e6ae4766080094d5c79243f3a2aab0ba48ca4c143a0a4b0f99830aa55573f2b1955c2ccc455708eb0f2482a4c172623f90f698574c165237890b914fcae10ba322b05494dcae7f9620449395c200410ba0cb5055a879743fea1f4b046587ccc196615ab04358ecca425738f905308af2a5c57085d04d585eac2ad63c050f914c8ae101609ab0bd587c8c2e4616430f69878f4172636051d094ff2e15261ed30b6985c8c4d32161295e5c2004145638f905998832a5b970b1d10228a83473970b331e6187c8a63970c01062e85c6c3e3615eb05f5827ac17b61efb061d8210414f20bdd046887664128632789865c55b43efd20cb8ed08f9a27e970a2b18a58e3e26e972b2104c649d2e15be24989da5c28741666082a99a5c2ab43ea216b09ea5c778451e12d4b99e285d2a6a9717a50ad2831ba72970b330405822e262970b3306998e7e27c9715eb041d4b92e19b60a3b051c82e127497085d0f1e832e44e163c4b85998202a5897085d10ac82a4a48970cb30b954e12e3d5a16110b24826c47f17339305cd4be2e3d62098d17b48d8e2771708010f24876c417620c890b0b4b62e180229210f5885c6c113615eb0ff58216c1736368b85248e8a475170c0904204aa2e1002085d0bd5821ac16660cb306958282c15ba0ae9065c4822e2bd60beb042d8356c4b31270b842e82a4c1a5608eb05c98ca4c73a6164b0f1e832cc14160cb89885c217474e23a0a9f05c2ccc11d52e0b853c857e26c171fe9050a877127417080b0625826ac2f560cb90f6a87c8c12f216429c05c300412921efb0afd877ec2bd61feb0b0d8566c14b60a1b0b248292410120a0917b9820a273e717f10f18821a263e717750f40487ce18ba159b0fcd857ac2c361efb06438221c4712089313d48578c17b924f3863a82f7271e716f505ee4a3ce2c920a4905048e5cc5ee70b7104204ddce1292171b044d857ac3fd6085b05cd8a5e4105135738f9a85c541aa5397386008252410120a090414899cc108136738b388b1ca4ce7085b0f2d89b8c2bd6161b0b3a8fe4a58e70bc504774d1ce4ea60bdc9239c20043e6233530b98831343d021ed10ae182c8a4f67169d04344eece67661e4895d9c2ccc1a6533b38ad485cc247671da11e094f6ce2caa0b450b568dde456420b031c38820c454d13eb39a99858325d671ef504204dace14b61feb0bf5857ec5e2622b39ca98fd0a796708010f2082c6269671dc505e285d04163128b38400822e43c8217389f99c7ccc156615ab06358ecce2c861f229599c57ac17b53333863c856124667174b051587fd46a67084d0fce494ce2c421e809c99c228410812933928c8200262670b25050f484ce16660cf29f19cbf0c10b92e338ef083384108126338fce8d4642ee52a3385f082b84108122338ef885a22786709710ae24b0ce180217e10b708210270671da51be94a0ce16be306511c9480ce2caa2ca30bb282bba6fa708010f24821742dd209e90b7b8343c13920a950b788349273a73293124c88d2263a71e710f404874e18021655062e879142f720bb90b6c82b647a4922d3842d820a279a71e3b0f9d83314194924d38600830442bc208409869c2274183a09c89fa9c252455f216549ba9c2bb41a7d27538b498221c2d0e212299a9c2e443e6123538b0d877ec56412d5384d2828543da92553864c82f7272a725c1062e4a54e13d6084098a9c300418ba2fc10bdc826041906387105ee4a94e792226649929c595418ee16e50bff4b14e2b361f9b0af58586c190e088717244814e73f217309fc9c2eec160e16870f4688e2414da089299c9c7fac113523938600831742d6a1eb5052782abc2bde1e8d10498fa4e18f62e938b0d8776a6d2709110b088359a75272f190fd54aa4e133e0b929949c7924152609e50af287b5269270c8706a94924e19d60d250f9982e2a612715e313544824e2caa1e451ef14bc4e18021fe10f7082102762717a30be24ac4e70e226509989c2a4c19e609f3059987acc2f561eeb15224a44e15260d2b0b9582ccc196617ab05758a91274270801065c85ce43f823c13853087a0258273005065c4d04e180209490438831c418921e169009c31742b36179b0af58306c3df615db05ee85b6417713de3866c82ee25bc70c5d04f58286c6a9215eb0b0d85b6c3bf60bb91b71c7bf417b926e3862e8216c14b61e5b0af587fac2c360b070afd85a1c4d4528e3842e82b741a060d2b059982aaa6ec70a3306a949d8e3fee1e1104b34ad8e2caa0d450ba282d9a7ac70c011d048e58c6a8232a29cb1c5ee469f216f898b1c5dec3fd609da9f31c5b6c5f0615da9b31c226c78861feb0b6c8bde264c70c5d0b4987a8c694a1faf0f8982b643e0e2d4105dc4818e6c720b5104584be8e1802094905a8820a410b60c5b052d857ac17d61feb0b6d858ec2fd60841056c8d9942b71) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb330f9987acc14e6082b051585eac175616b30fce834746fed2f0f8b8e827226e1f08010f2482174196a0ab5066e8247c1a021f01040685d2c11960b330659879cc3c5617310f9887e742b520d291a004883e19e60af30b7982ccc3e660cb30539820ac2f560bab04598dfde48e60a1c93fbc2dfc2caa24f7067485bdc3dee0d0f0447879dc2fee1e670b018de5c3d1e17eb05728d52453ce1feb0fbb82a1c3f4a23891acb8cada49ef0d3f0b01894442caa26771f3b87b9413ee091f0bcf8339c3cbe3e331bcb82b941a5629e70599829bc18961fa519494f9de15be2e7785498c9dc7c652677854987e3c58ae32778b95832cc15d62946963bc353c16fe37b71fdb4e1de196e0a1106734c1de2d6e0a110b734fede176e2fb785088779a6f6f08010f24822b44b6e0881064082c442c4e35b79c4d8f8ca4b6f36b7065b85edc3c6e16b70b0b8c0dc136d36b78b2a8339415ae1e0f115b4cade61260cf6915bc9444426e1ee504fb8247c2f3e1f1f17898580c7c6617eb0f2f834ac3fd629e71aa482ccc150e0a6f062588e24652609a5184985bba426f2837069f4f8de15262491040182ff41a562db912468826c16661ed305158f70c706f0c1d0fce4a0de15be30378f248db147c660d2b0b9582ccc19660a73051585bcc3e6215a90f248272473af0d2919cc4a75e14d216690f34825a448ae3157116b8eb5e18ee08cf05088205a45af1e49186b87e3c169e0d470f8b8801458ad30d79bab8ed5c2c2e0a1106334dd5e108e0a110ec34ed5e5cae172b065985bcc72ae0a1105f38339c4cb13957865b85edc4cb131578f3b878dc14221e66972bc200458ae26251f19834043e0216b7148885b9a58af164f06278f8ca48af0a030ffe8240c117e16270bfb8355c413537979519830024f2f163119a54ee5e2caa09150f8c82892472f1e891222826a4139135978eb6877c4467539978ef887a22532f2e3306004c65e14c6159904a1856f25d2f3f5311d34da5e15ea098c934bc59546c2e0c5c954bc5b9419ca0ace914bc300412921655064885a44168e16c70fa3835143e3209151cb14dc5e2caa0c5d0b9a834d47ea6085b052d857ac3fd616db0583857ec2f720bb904498c0ec19253617940b85cd47ea6085b052d8796c2bd61feb0b0d82c1c2bf63aa6940bcd19c471229a713d3831742b360b0711d38324c14b61e5b05318318c3fd6161b0afd8d1ca53cf17eb17548a69a43cf0c0104a4831742d6a1eb505138255c2e3e0b5f0eef85f7c2c7e15810aee8293c12de2dc70f4682eec10f60c7b0af58306c2c36085b066d8321c2f361f070eed8fd4c47120a490b248324c2ee20c25041487fc45131326786498fab47ea53c67850d8210258cf28f306004d19e190e0a870b43857ac3fd6161b0acd85fac3cb623a693d3c57ac10b61efb115388e9e180209490524859243ee2177110fc4a69e18ba09eb050d857ac2c360b070efd8ea9e5d760c929553c98946d26164e9153c7e6c2c3621ba9653c59542f4e0c3705df8333c182e0cbf0fff85d14794537278f3287b524e4f166915414ec9e1002085d057487ba412023c709693c7e8c14253527969d82c2a4a4f1e150bc8855e2524f294d06954c49e528e0a929093c2f6c147633329713c566c2f3615eb060d827ac2bb621789113c217411d60ceb057582ccc3e660cb30bd587f2c2e561f230b918310c15ba2bc7843e8cf1e18fa086c91e3c358c17253dc785998e51a5b8f163f057687ada4b8f0847057687e9a538f16170576828da438f2ac71f63c7ac413620c310fe88c5a2758f24c31ae44ab1e2e36089b0af587fac13d61efb04ed8874a718f3f4312618d8e47b0120c784008814c73f226bb1fa549d1e2caa16930b6d8276c2bd61feb064387aec471235729ca3c23ac528f0b1d05c94c51e6c8e17ab15de82ccc7e393647854987c8c2e4608431dad8230c172608eb05758911e16660cb30b35855ac2e5639909fc3c20043c921655054989bec3b4a0c651a7d8981c680e0d4f0f9185c8c2e8a1ed30b8e8aa0c172620451812878a41a520aeb0599832cc13660b7304a5822cc151215f10f40831047c0e2dcb12ac85ed42cf208c116fd85fa43c4e16af0ef78765419b226411a58826e27c0f085d0b1e878f411812607854987e74577a0a2b0b9182ccc11d62cf89a03cb4ec2f552407858e88112700f08010f2482a4c163a2a8305c9881141a520aeb0599832cc136608b317c24b7ee2caa1e110acf856bc3fde08a7104987654696226409b7dcaeec4df7375305db4ebee10021e490ac8828a43d020c2105444d3ee76f624fb8ef38e3ee163a2045150682ccc3e460a7304158a4ec3e613b7b8400879243f3a0a2b0b15878ac12563379059987ccc19660ab30699833cc3f66177304b98779c3e62353b143d827242ca21ef106a082a2250f708010f248564414521e811bddc57c4151127bb98a88c7cc14192bbb842e82c745a962a0d0506858343e461723063e858f476b521bb862e8b14c5d770c6305318d1ca4d771f390ad28288411b132bb85b98911455053cbb842e8dcac166617ab0ab587c8c2e461e130b09828f410fa3b5a939dc2a4c11d62de5199dc26541725233b8f4482dcc5a770b1d19e24d4ee3c921f911dd98272252771e4906948313414393e3b8400828ac3c56092b0599832cc15660d330bb9825cc13123e390f988a0ee1a821e80981dc26f46dc5203b8b4c8276417b92fdb8400879245b7221db102c823ac15d61eeb0599832cc3d660a730459827cc757121db8400879242f560a6b059987acc1a660cf31edc48b6e50c20a0c9e6dcae642e452cdb8fd08fd1269b7085d054987c8c2e4627fd1dad8230c18fa0b931f0588cca76b70a930f698b12a66b70cd9045248d6e14f216f89eadc7bd410622f209aadc210c7731255b860e8aa0a72b70801042e85eac10d60b330659834cc1a560a0b04658e6ac117224eb056e82d6412fa1e810eda8808260b729330f404816e1292083b061d857ac17d6085b0f8d8da6a67371f231d49859327b37) (ReplayFast.packedGroup 6 0xadcb490c79242e921f4924e087a9418ca17a50ad285b5c6df675c12d1082edacc431efb06438ac845c915a218abf85dfc2caa2bbb3410834fc121e159f0b6f875fc2ede08a70ff78779c56de08e93b6089a5ad0432fdb040082174680e3d8f0b9187c8c1456162b049582ccc3e660ab3069987fcc1a5617f304b987cc4645e159112f087a0414ba1e3d0f688831aeb83080b050582ccc196608eb04359a70659d61722a4e0c2a4c71f21f9d11558dffcfd830b330f6989a42dd832b210b088cf42ed832b210f7d89ba42bd60c09161456b06141608cb2560c32e411723dab040058b061002177305059730613121e89065c822e42e822532b260c566c4de248c0bc60ce02c7f4a2c672460c31742b36179b0fcd8b14c2bd60c1b0b0d8321c2bb6088711c485ee41772303b04495ad0618022749062e5cd06139a1ff4a9a0c5ab456f1634184008250410e97d419b4583002ba832cdb04005b50618ba4b8122a08b86440760bb8a2a0c5b6c13b615eb0ff58216c11362882a8a0c7924441e09c8a0a0c25242caa169304f585fac143615eb0ff58586c2d760b07052d82a1c3bf608291b1c88e2472a60b95058987cd43dc60d1506a9591063c926f8104e4833cc2de60b330659829cc16e608b30f988a2bc645d6f818f24826a42b523b2eabc0ca92410016781852d87fac2fd615fb1bcb88aca97031efb0afd94e062bd61feb0b8d8296c51055d818f5693602db030c650b9c53606180216550ba2878444ca21efb0afd877ec2bd61feb0b0d85c6c14b60a1b1b1c9ba06136231a12a405da0610ce168305a359a061802165505a2826c43d6209510be882102a5031ead054690a0617761fbb0af587fac10b6089b1341552061aa20840b240c252456421efb0afd857ac3fd6171b052d8be2c81030a3104145fc0696020948af80c59541ace0ae5050b5dc0618020c5d170c82ee4f6030c99044c8ad22d6031e030b9c52c0617761fbb0af587fac10b6089b04148d8e44d354d019b1c8cd2aea030c5d0b4987a8c13461f12bc80c792415265e010fce8f2ec2ba60b2912488aa643da95e018549828ac3c56092b0599832cc15660d2b05b5831ac49221613056985c8ac40316ad1b4b50806152616651f2c8ba7ad8030c010b2a831742e8a2e192200c2ee413b21ed91e925a00611d60aeb0599832cc1316168b1fbe4fffe2caa094504c24dffe15260b93047582bac16660cb30bd585cac4932376b0f918e92c589531ff8644824943da93eff8bf487f125dff3abf0b3287694163a34fe957fc5ff418062f4e917fc5cfc2bfe16830ba74d3fe72fe176d0f308f5fc4afd30ff84a48216c16b6086904144ddfe12921655042d87cec10520b950b524f5fe15260c8f1c128f63a4aff0b7f133f4e5fe10ba207f06ae85d744cfd3e7f842e82c8c177a1f22933fc2a4c3ada3c7f1ec78f37c6df13c7f8515824ac16660ab30699825cc6df22fce903fc2a4c3ada0b7f1c1282a4c1a3a3d8f05508222417260ceb057587ccc19660b4b0fe5825ac17960cf50671856b410d93abf8400821747dbe0ae90b7487ba413d20c8f04ae85d74427e1661059c8282c19661e2b0eb68847a567f16db0f6d857ac17d61e3b0b9d82b14772d393f855585eac1a061722909fc79243ada352712938a0fc423e1e2b0495832cc1566177304b98262414521f30941fc7984553a1e49120387e7416661e290594830745b960b7304c582aac2cd6156b0b44857141a061fad16934fb7e15263b9f1baf8b37c3ada211f1b7c88b7e163a3cdf917c822ca59bf085d05498328c1546165d06ae87a4c66be1661134f4dd7e1456289f0599834cc6df1335f9bcf8a17c1a06255f1b7c89a7a4abf0d330b9982ccc3e660a73062585eac175617230f24875b41a3a1f9d0ae1834a416520b310b0287b5250bf1f6d108f8284c6df22bb30ab54de7e2eda1e61108f4ee7e155616ab0f5582ccc19660ab30699879cc3ee636f91d4f4c67e16321fc490cfc7e44183a1e4c974fc7db449223cba934fc75b4623d3a9f8f2487cc4793e0a2906444f27e10021f3119178564418421e80944fc20043c920a2b0f15824ac16660cb30559834cc2ee609730f988c8bc2b220a290f40830841911311f92178847e3c921f9d1222834a42ee61f310659879ca643f232f0eb68e07c115a341f86a78907e3c221de69c0fc353c3e4e1e1112698b9bc3bce29e71ec78f8ec3f4a176e99f7c20043c922499069585cac11560b33065987acc14e60b73062582bac2d663b6f04568c8bc3e6217111737824a45ede17a5063282edc2ede29e7113c4bdbe1526376f8f6a8574c17253b6f91b78adbe176e16110ef348dbe18ca2d6e9eb7cc74c13112d6f8eb6826243e4e08011737879c44271216f8b0b8319477152e6f8f24894bc465e171d04e4833cc2de60b330659829cc16e608b318d78dcbc3ada17eb1aa48a79c3fd60a8711c48c24c4b5e1e1105c78a6bc2f1d25af8fb38239c535f1fa51ccb4c6be115a322f0f988bcbc2fd6354914f387fac3ada0a8711c48c24c515e24af8ed287e9418dd28af840087a2413120c21141d4bcbe49a60d4e9b97c934c58660d669d97cc8bc3d123f790f3948cbe176e091106a74b4be6d26352f9312834da4a5f1e49124c85cac196616f317874f8be44f22c330b334d8be47720a929317ca75c445e0903069f4c8be115a17309117cb1dc4fee08ad16e7834fa485f0a2b049582ccc15660d3304b98bf3e3c9217310f988ebec1a52263299e7c7aa42da2283b05444b73e10021e49060185ff42eda26cf044083204162215a71adb49b3e10021e4905bf89444619e0a810b40876c417620a8914938f8ca619f370f17a74833e2d861ec305e84bd3e10021e49042e82a4c631e0d490ba48f63c1456162b0f15824ac16661f33065982acc1a6608730f85823ac1a9617730465825cc2e621f31143d856443f220a290b7487ba42e02087504c48203412aa1d7518f282f427b1f1e490fce82c741a521f3119e2829ca631f0a93154185bdc13263e33069582cac1156)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5305ee88d9410821e430642825442bf14a0986008ab1c7e862a530b6d87b6c13b615eb05f587fac13d6091b06ad85decbfe208410fe882b64116220631c04823e47fa15ff1844c8f52adfe31e810eda82032efe316a904e455fc610020a4104a085932f7e30a5b1fa187fac2bf62650b9f8c25242caa09150f8c87cd413721f950f8294584105155f19cd5933c2cbe32e273218928c42db6349111d3527c62db617eb0afd8994443a541f18fa283492fde31e4910298e7e42b521f31069482722cde3165519a587d444f2e0a31053c95b845a320b1528b08250c3f315cf18b2a82514e2c14cf18f969d3c612064d10aa78d5e04da2164f184818e6acb58178f1849c8218414a20b78a478c2bb4502d70f18b2a976042eca40f185dc9ad042f715f7184f594e042fd54f718fa899dc2eee32b210576985c2cee30c010b2a831746c721f69042d8296c2cb67f010af587fac1836171b041d85fac3fb60ab1041888a7410821d99053a82f74a2e316f50b46585c62caa5f611b488d8e43ed20a5b3f8087fac2fd624a2a338cdc5cf1817a718b188818ab4e3171b1261929c62bd61efb1ca9549c63c925d411ceb87cc2f8e316050aca571c610ba0a93056e85cac19660aeb3c8082e4af0e31e4905398cecad0e3311f3220521c6147e160306af541c6102e08bf0f088233aff630c0104a4859542d260c230ace8930c946220931b1c85b6c3db609db0af582fac3fd609eb0f1d87cec79a60c3b0f5d8561c198a08a52718822c412420c310420820a411320b1505fc87cd43ba60b53049955ac669660800b358c7b3c171e1d6f1fa195f42d5631e49060e90ac2e5631e490ae2878a485632c4b064e82722b963300531605b2c616660cb30699834ac11965030a258c9944681224d2ac58c2a0c4ca21f030f7d942c6731215eb10a8502c618ba0c23042d8316c14b615eb05f587fac2db60c07045d824ec2bf61eb9066289944197a0ca505be87a0ada6326a92a18534c618ba1693061182f74bc620c01062e8254416a24e3104208ddfc3fa208fd14b8578c617f20b5305a1538c61802094904a882d44108216090414568c63e463e7f1471528c618020c5d042d8296c2bd61feb0b6d85fac2bf644010bdc550c643e67d40b218c31742f720bb910bc85a6413b22c08b818c31e41309503193dd82002c0630d2b1a2882ccc2eea6fd18ba5828329fa31e1136a05df4615da2696abe8cd8e4758d67d1bfc8825fc680e2bbb0b9187c8c2caa7e5120a89a344157e089f05ab82d7c197e1f3f0f1385cfc2c9e1ff705729db443c7e08431dad8901c11860b3305158f00c3f3976d18b2a8901c16660b73051587e7455060d1d1222893ec1852093f0ed287e942e8a3f870ef7855bc1226395320a08de5c970168d1954e820043c9216550fce8aa0c480e2ceb0f14830741a520b330575826cc16e60cb3122282a2411661ea50b6b876942be21e8106208f81c5b9625590b3c87dfc49f60d4f0ebf8243c2dbe17450b418b7ea82a326fb0b3b5f9462caa31473ac887e741a3a38fb058e908043b6e3cbb0b338d4bc10ee1e17053b87adc156e0c47069b824dc3f6e09b70adb85ab43d4a0ba5043285d149b0208b736a087cda80a316650f095fe462e12097f15dd89bec680e17230f9187e0c3efe31471e5d87a942dae0ba504329d6443f3a081d1c7d8aa9cbd217591842e82a4c14561e2b19bc82ccc1966306b047582dac147a0b9306b18204abd231655054983474163a2a8305c98811418520aeb0599832cc2cd6156b0b958e644188608a70ff793c44113e173f0f1f8593c2ade093f04f387f3c56c60aad0474824543e321f51102d82fe29e230d4f0ebf828bc2b3e177f0fdf8779c121e16df0abf85dbc3d7e2b631fd585c34da816d1191cb879229a231e4905499e6843cda52110f6487b94178e08570b7b827dc1a3e1d9f0bcf8317c13264aa1299087a9414ca17a50ad28797c14de781104b687c7aa4235da112889f982842315eb051d87612b8231f830afc5b0464f2e43a10ec25d0465ff20a92aa08cd7243d5a5f60a208c25b4197d7811bf9087fbab0230c5d0b498560c2f062d18a808c5954168a161129405ff863dea1e2caff0c317470162b211fd28b19c2b36179b0fcd8b14c2bd60c1b0b0d8321c10f6088711c487a3411261ebd13915d7862caa08e90b728f6ca8bc3171b044d857ac3fd61efb0fdd8dd2aa3c37f0132408263283c31ea304d185c4abdc30c5d0b498760c2f063044ab70c30047d020948a370c216ce5c215eb04a885c6c136172e186008216c14b615eb0ff585c6c2fd61eb1041882102a9c31ead2270593863ada0bb6a270d7d846b923639042d8296c2bd61feb05dd85fac2bf67b60afb0c5c6c113615eb0ff5827ac3df61fbb3db0cac8449455b61865c9ad8611721619050c8b6a2a6c30a9333308f2e419720b33060c85eac6ed6172312108b12c13a6310aacb0c55b4165d69618ff499984197171618b1885ac2a2c3165505a282d442df17e61bed087a9414ca0c650bd285694a4c1666184058282cf4c30b330659834ac11d6086b102c549862afe7c60b130c2c1c166a1712be30c567c2dae08a73a305318612da0abeba30c243c176e1fef04b69ee82f0c30a870b4387fac2c3617eb0f2d9ac82c0c3083b061d857ac17d6085b0f8d93402ef43085d0b2182b7454e209aabdd0c34fc2dbe1d7f0bbf87dfcfe42176eb1d0c86244f2d43a196e885c6afb430b1d1bff576861002085d057485ba41a1e1f3922d0cb4ec101579a1840082174fd420ae90b7485bdc1a1e75c10f9c5fa8615265aa1128891a8413261e5f053294c828d4349c1053287dfab5431fe3349090a8295430a9304c9832dc18ca5320a150c25fc81417ca18600825242caa09fb0afd877ec17d61feb0b0d85d6c14b60a1b041482104172a39f2a050c267c55057f21a590889e44d2e2b210f7d857ec2bd61feb0acd8296cd6433f533ea052c861436235314f354c8610ba329306258592c3c960b33065982acc1a56270b0505831ac56d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd0bb1cc2694118956398b2a829dc166e15b70b3b8599c168a54e1291cc32849a22352ea11cc21742e463a453a088af1c2b8574398b328f2eaa873085d1aad82a4a8873159b253899302b073395310e95a0e62caa16930b7c82fe43e6a0a7906a18fe0abfb3085d0549828ac12560b330559834ac11d60c6b0f918d56c2e4573d98b2a831742d2617830adf831fc175e1f511b48858c42e3660610af5857e4147609d52f705c7661802094904d88a4842e3608410af582dc445a576d98f56875fce5b26ad905175eb667f4a2c66ad6cdd0442e456ad98b2a82d1489c172d98fbf8353cc5b3156d3c6c50b661456092b059982acc11d60c6b1d225536611363b210546513662d821f98bc6cc2994797558d986508584481b24d112f84832fc9eb140d986678aa9c9eb26f5984b68aeea9eb31dfd13175dd6618d20969056a8996419e616f304f982ccc19661eb3040585eac1166172b0f75981643bfa17230f918e91440b274112b2c83284ab321e4f04a78359c2b1e1d8f055687d44d5122996ab2cd71643c9e0bbf0af3856fc105e16bf2acc8e6ac3c7e75e1282c85efab8b31de72a2c8353cf3320d3eaa2cc7ab43afe177f0b2a94164145e0b45227087dfaa0b3156d171558166b3320d4f124c85c8c3e4620593a0895664194239ab0f5f830042caa15af069f8779c3f7e0a2f04a287ab47b363d5b2fb889b62ab33085d065c88dac677179999cd5887aab33323c31d225a6662de64999922589262e33315eb060d87c1ccc4141998ab68f2eafd3308b30b9595262dd3328250ab553a6619ca08e929a055a6617462608b34cc2ff410061f1d162556a6619e616f304f982ccc19661eb30bd585cac3dd624911d22532661a660d2b2a4cc9264c0316499848787dfc2caa0ae50bbf85b7c145e4b290f5f5826617fa0803058e8b12abe334f19069f5bc663cda67d0a78cc217415260b1d05c9823ac1666098b062585eac2e461f2304e1895643f060843051e878f4a0321e3915b1875fc483e1de70f248aa0c114e0b290f14855fc2efe09490b2a85a4cf8320be5040a8315c2bee171f04af82a7c3b9e0ae50fa893ca42bf17c198b6b8243c3efe16550572910642dbe6818a20cc7b543f8a0c9523b45a0663f4a1da52b4487efaa0330d4f300ccc0149a2140198549834cc11660b33065985eac15d64fa8b3f4c75b4ebd22a830f248217416520d291a038d49c3ef20b231eac830f44ab14de99da588fe2ebd31e4905498310c1486255924148328486d21e5504aa87a54192a0995102282e4c58962a0d059982bac3dd63d5904c5859ac19661eb305fe87ff42d16172b04f98231413921e29068e85e8c178a08a70abf903a43afe60e90acf95da2c1d30c3727b4503a62caa203305b282b942f1d4f698acf85dfc8ed157698ebf85b5c8ed3090f0b6f8779c3f7e0d4f0ff787afcde12176ea1b4d05a488920b1d04008217415260b931625833ac3f7a1f3306398222c2e0a0d1d30b4c2f043ba141698f248217415260d4911fc82ccc2f563d590ad48327417262c4b067587ef43e66088b0b82509a616fe7c69bbd4991a456c617670b738d01c7ab16469a4348f894179e51a93434d41a415254869856f8c964a35150698679827cc16661eb30bd587bac9f535f2905c95dea615be7ba8abd4c300413d60d1b1c995eea610ba0a9338d4833cc2de60b330659829cc145608b30fce8779c6df248290b989e1c45f9e0bbd0f6985734a28171a98ef3946a63c920a93058e82e4c5e8a15a9225453aa614561e2b049582ccc19660ab3069985dcc12e636f9342454aa63c920a9334448dbe411660cb30b7982bac17260c9d2254cbbfc139178a98b2a87a9412ca1765067b87ddc706616151e195fca6132a0904af94c7e143d861722a794c20ec187615eb05f5827ac3df61edb1bcb9dc0296531e111d6394ca6cf023638b194ce6243d71432984d585eac2ad62a050491534a645be0a92ba94c956c3f395529840082174196a0ab50ffa564a645fe47c93d1482afc131e095f0b1b8219c3ffe0bff0b1f828fc2f7e5d811b7c8285af4531655062e85a0c2e060c830f9f82d5c1abe0b5f065f87fdc113e1e27049f878fc17ba36f904f385d14a5114829afc487a9419aa09550baa831942cca1da5154e87e74b7921dfd222451f263d1e16830bfb56f263afe0d4f04878229c2b3e165530a4834c42e8a5ac9069f820043c92085d1a038d49c480e171d058e85c8c16662d4b181285ff418062a831ee19dc2458960d29057487ba42af15ac98600831742fea1e110b6b9e3242d6a1eb50eef8347419be2a830b56830a4fe02168cbc64c2b7c10021e49042e82a4c680e0d1d120385c74163a1723059182ccc604a1fdd154182dcc15563dc305c98340c3c521679067582bac2eba1fbd054487ccc196615f106398222c11661e810ee8831042e0a2dfab0a4c2174a49217f50ef39c9243cba0b5d169d8e4facc931deb0bf582fac3fd6163b0bed9c0c2e4932eff154154926f0924c490bfb8279c163a267f154153126c8921e67173b8aeeac8932aff2224cd01c2e4578498b738dc3c1abd68498400879245f9e322f0f988cf3c13917f8995638e722bf130adf0f07956229f130c010b2a82bd411da620122f09478417761f690af58f56cc11209b0a1c4c200410ba0ae90b74879dc188a0b38aac4c8cec3de215f127449662610021e490515878ac16660cb30699833cc2ee62d390f4053a26480e0b33195d55a262caa0ae5204487fbc9fa21ebeb544cb244b9e14a89856e8258c172552898efd92e042c360a1b1bcb57226188a70891c7c834ac2e560b33065982dcc2de66d10b444c2914d0e1488992488584ae1130c45124c93442c1131e5114a950226cd62156ebf84cf82c14555f0986229d3c2de1316550ba29b502ee130801042e832d4156a080cbd84cb9dc141a09cd042e82a4c141a0c7d0f698570c3b560b3305b9828acda21550984658332c19660ab30f1587dccda2149098ace87bb2e2130c01062e85a4c2c5a0c2d0be182f0c3dea) (ReplayFast.packedGroup 6 0x87b3f808e6841836179b1122542562caa0bb70672823a42dae4f14b78ac55b4628d4f15a9a087efaee2b1655062e87774186e0c17053b859fc962b1745274c5cc563ada4614a98ac25241362668110865f4561a6608b30599832ccdcf175158f7d8776cca2b0c01062e82ee4f60217b8b48ac34cc116616b30599832cc3d6617ab2f0ac2bac11564e158f91950e42e45561586258f5e43c954615ad0a97f64ea515a15ba1c969942cf233790fce8b214d2ca59650ebf83474934a1e390b6b9205412ce0b870f739959483c948158b2a85d14cfca22ff2bf294f942d06095f04c7858fcddc957e5bb408789acfcb08a70abf94f943c2243e50afb85c7c83c953e585af87fdc83c943e586008595418ba090f20f285ad43d6a1f5f066f82ab42d1a1fbb3f8087fac3ed217511338507963bce157f0acf9bb961a7e1e11267287ffc2f7e1e7f2ec097dc4a5124541058e9c3c415de1fa5115582cccbeca32baa672c5a0c163a177f227259396a5126170a272d37a4beca0c2933e887efc3d7e0cad2fb894a24fe0224a2afb2c7924152667e905c9937a411d60ceb05758352416520b330f99832cc1896084b05e5856b4444e08890ef8856543da965658b2a85d143c8a7c68acb2cdbe45fb56965abc08aeea92cb0c5d055885c6c113615eb0ff5855ec3df609db1ca982ee478860afd04fe828b2b4cb085d2a528783c5b960a5d05db9d0e4e54a6064ae32c31742d261ea304d18305c177e167f0fd787ffc735a369122a09419679222a54b032c3474dd4a49a50f1c9ce9490523407042e87c8c2c7a1e3d154e87924ed4a0a92b9d2cd01c2e462a9d054987e743da62ceb067582bac3e660cb305d5822cc2b8659292f8c526961a9e4c993f4c9869616660cb30bd582bacd3816ea595dd93a969a525780bb52c7e749bd21ed30f14881141666380705b98deeae54b74a50fce828ac42664ea8be52d69c4a6523690b652d69c415614ca58f08834fae94b2eff26f4552962e121e0f3c525129615da7f20bc52c5954b48a7a450650930943d4a16e51e5d87dfafe4b0d5304ce858743c5a1e0d0b6655c962caa08ff04df821fc2fce1daf2d38823a44f2d53258b2a87f9c11d273d8be92c25242caa169304ea82c542e2a082906a985a74146559258600827ac14760841056c82e12c24b083b061d857ac17d61efb0f6d8e54c2f7156258600825242caa0871063887d5c152e0a67066b87a5c11d20b4513cb8fe2c3f114c258453828bc121e16df0b6b9c0944df61f7f3c6c94092e04b56852812c5dfc2afe0d4f0acf859541a8a51c52ee2875fce78a1f7f0ef3969c4cf0234831ca65cf1610ba0a931a0387c8cc28a1722aee2c9bec3efe34071e5d917e4174a1f230b9187e0ceb221f9d040e97a42a38b08010f248981c9bd20d490614878a41a520b29349c9d9e416620bc12e2289bec680e1f230b9199fe43f061f431067881145c360b330bee876cc189617610620824742b9a7e390b0287b543afe1f7f0f5f82e94fe721e632ea2992e4f7e2176f0ff787efc2bd63f530f8c85b6cf9427c44aea2c31742ade1def049f87c64f28a09d936dc5e51618021eb90b6d857ac13d63a8b1bbf58516480e2dcb0f6982ccc2c7a0a3d16a5855ac10260bad0ffa5e9169a227f90ad22c5b5c114e159f0abf9b112a48b1655047482d14a8217c45932885ee2b88b4d292ea05b1162dbe7444a622c8eac1999744584879a414d50a4845065093444deb22aa6a422c30042caa0c5d34c28339456c6177f051785dbc3afe1ebf0ef387c6411d22471170c87ae43efa3153122087dfc79760ba5068e87fbc3f7e3b412fb8821028b0b0841053c823442df169858bbf8353cf1b256850ebf9c2141a7e1ebf0ef387dfced0b1ead356c55a169a5255f0b342c2bac59d546858b2a85b943eca0aeeb542c59548bf273053e429d2142dca1f7ebe42c32849a222fb72c6c8359ae90b7f050f1c85e94810a177f069f87afcedb21de6b842c7f3c105e76d905b350216425629aabf82c5dfc1a9e1d7f2782c595456c60a2f0f5f8779c3efe1fbf0474969c46d2173058f2482174152642d915c187e743e46172326f48c7143da61e29059494fe459d5690584008792410ba260726f4835243c520d2905949a4e4ecf21f31059883284178258f9317c9e7e48bf267f90bd587eac18d62b83150682ccc3e660ab33f1c834cc3fe60a8b139d8562c3cd61e4b04ca87a043daa1e4104d287d64118a0a5d1d8959fe610ba0a930f9185c8c419e204505c994fe65c360b330575878f4147a098b065985f143f8a168b3b1c517e610ca3cbabcfcd33e493f20ba51e5d527e6680e0a930b918833c408a0b93059982bac14560cb30459949c41a7e177f0ebf8353c2ede1f7f0b4189a5ac5f316550f5285b9419ca3cbb0567533e62caa70f90f5285b941aca3cbb0f0f563e673f2401912a19f8e2e1f30a932abc92de42e4620cf102282e4c16660ceb0bc58312c3e661e6504259f1c43da94b798435831ac57062a0d065982accfc721f8b0f25826546e4d55798f248352418520d29349c9d9e4d4f20d3304599006416660cb33f1c9b9e62f560aeb1d225d9e614e61573059987acc11d60a6b34e05a9e610020a93059887cc417820ca12ea087a0418827f39223c85c8c2da62a0ca23cc595410ba0c5d1067821f4541a3b5b0f9185f743f060d1d048e9c6e43e7e1fcf065f8593c3bde156f049f878fc1a8a1f192adc990c43d721f7d36dcc7b6417ba27eb3e50556e62db615db0af58306c13d6085b0bcd9ac82e373177f0ebf85954a5720d351fa98216c14b615eb0ff585b6c2bf60d4f3df8899443d9e643104e754ae62caa0d4f051785dbc3fde1fbf06a2997c4f9422650b25cc300418ba09eb0f7d87fec10820bdd1328877d42bb215fcbf9cc2174d6721f230b918833c408a2e1b0599828f42ad60812b59cc21742f561fab04358ae0c16661f3306599f8e43fe61e6b05b589cec10261f59052e87e8ad2730873063982ccc3e6617ab06759a702fc730801059887cc41782))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b2da9968fffae65b66492996c761417860a38a196cc0141a6608b30599832cc18960aeb31c687b528a5b1f9905ee82704a2e1692d855689722925b172d326689ab2a25b7a2d0f6a584b614b2422ca096c2524107660610af5828c445a5762d8b2a82514a45a21891ce45e8b61832097912ac8348a945b08b9234687812a45b0949042d8ae22845b0cf3057985bcc16661f3306598202c171608b30b4587d14e059682d85458762c83e1702d8400822e451660d251cd585f04aba96fcd86258292c2c960b330f99832cc1a661e0b054585c2c2b160a0b3ae658f36129216550b498216c190e3e1b04145d73610021fe90b9c8a4cc19721e810b2082904bb1a157904628296410f17ecd8f0a8aa0abd9b0ca104c89db329d9b1e7104e45db363fd20a15065c8202c65320c0aad66c25243ea227970b8d8b4242bd615c91fe85f336192a0a591ecc5b3363ada44cca666c5cac19660aeb189359336a8721f22a266c926418ca5c8904558faa4600970cdbeba828b2a19b0b1d211c58336aa52174b109995422be9b4ea5119d8901c166617ad37e859d363c92085d0549823742b261d93045f876fc3e5a171d2b2696534af020d33045982ccc19660a2b0b799c932b29b08011f1c87a24b3126d110bd6833cc2de60b33065985d2c11666ff0ab26c792416e617730599832cc19e61e2b3926ce0dc1391524d852c832546391424daeea975d2f89b08010eb982dcc1896156b0f4485a243daa16410eb882714589608030f095413618ba16933d6c97f842b361f9b1629827d42bd6161b05ee8321c110e0863166152e365a76174ab9c6cb4ec1895538d84b48b40ac71b169505c950e363d5a2b78bec6cac8479455d8d8ff485712db1b0c43069e87de2eb1b6e81060055636155a29c8b2c6c25b4680e34dabcc6c22cc2d66395b065987accbc29518d84a485fd49d1a668d05e497dd43f6d4e8d84a487724beea0ab6b346dd434176d468db0b482002f51b0c010f7d877ec2bd6161b05dd8286c4db20a8cbe46dd8342ca95c8d8b2a87a942c6a4d0d0ff182d9415ca08e5045b834dc3e6e4d11398682cdcac720d1d0edb85ab48dc26f55159087bec3bf615eb0b0d85c6c14365314b986d3d54ccaa15b7052c87ab4bec23ec70b9b5343683321676ba86c25242caa08e937ba857241852500d2106875fcf14a6e0d067285b942efe480cb706d7f54ac1a30cabb06c2d14a629560d851785954168a0b511bbc826c42e3615eb0f7d85dfc5641420d8b2a97f54729a780d0f1782d1416a209b118f596042f01b5e55051785dfcebc1480daf2a9db64c669500d84879b3d4bfea1de6bffac5d4475055ff5869f9dfd4680e2420bbfac59543afe45f50f5f85d443d5a177f0b6f997d42b5e094504d88e12c61a2377338ec87f445b1659d4b2fac8b747ab145f58f5f85d443d5a46f50b2a85dfc2dbe1f7f043282994174a176f06a787fbc2e8a5d8132f851bd62caa177f0b6f97d84db6a09b10b2485d142ee20d4f0bd285dbad9eb16550f52833943eca0d652cea513d6128a39c8bc7ac55b4b48a68f59a038c49c3e461723120382bac18862446afbac229cdeeb16d72dba53dd618ba6ec111c4826345042211b044956dd62afe7574b5bac5954168a35c90fa887c6c4f8608ccbebac86242af55d7586008f56c4c0a098cbabad15d41a7d5575860487fc4adc145758600825242caa0c5d2a3a85ad43d6a09b50b8f87b9cdfaa08e9054682eec10f615eb060d8216c2af6179b04149f1d43d4a16e520cc858faf8eb0949052482ea42f520c2d27ea551d63bce1655047497f54a66a178d0ebf976d43d4a0ce50b72835949f6a30cb3c5253ed68332468505678787c142a1fe9332a9475414b21f23125885eac10f20b330f05576d6b36a394cb6dac566c2f3615eb060d827ac3df6087b3db0566d62efe159f06009bcd4bec274b51bc298ad410821ef504c69bb0456421efb0afd857ac3fd60a9b0acd8296c474e0cf0b15ac27ac964215eb054d8566c19e21648ba5ac25241aa20a750658828c41052085b052d857ac3fd60bbb0afd8ac842b195f35985885c8ade6b1655186596914680e3d590fbf856bcf1b209451ce48c3441a9d5335a69a87afac66b1655067285b943c9e62d90bdf534d6729a1d7f3c9a554d6180209eb0abd8e4e2f26b177f289a564d62caa09eb1490857acc4c151358acf85954fcaa6f152e6a83004846a09810f7a820c43efe75e11590917843df60cb10af582c6c19a142358600825243efe6ec1159087bec2bf61dfb0af587fac2c36171b052d8286c1052084105188330419615fd58b568e532dfab16ad27eac347419bd77d5842e8ae0c3e46172314898310c51a16bd585dd87eec2bd61feb04f58216c11365314aeeac7ab414ea0d512a6c826c2abab08010f408c9c416c179d58f60825d2b3ab1fef0bb78353c643651d5b32a8310c1ab24cd4bf6ac7a042b8217e9149953b5612920bbb0fdd821ec6f0a15eb0ff58306c4a0a085b044d85e6c196231790414573561a3a4b54b66ad6d54a4714cd5842e82a4c15ba2c4b3f60834aaf1ab08010bd5821ac16660cb306998282c60b540d5862e832f4117a15c0b7aad2d541a7d4f55b32a835649ca9575586a982a743bc61dc3051956d5619424d11155352d56c72a43550650934445a5d435584878229c2b3e177f22aa8779aeaab1f2319cd8d3942f55455585db8595411d216d70b6f85954f8aa1fbf29a09f9562dca5e558fbf8c32c628d4e55b33087fa452667a54b32ad99843fd21738bd2ac200448420a430ff48285479521fab05208f462f8ab16550b1a82d14128a16d704008353c145e15af268899984590a2421052185eac3f560b330f9982b2c13961d8d2bf887a042cb26f150fbf923c42ede1fe90bd285ce2c72b26250acf830042caa0c5d3d4a857a4128e1717049b8259c2c1e0ce50ba2823a42d5a2e190b6d8276c2bb615eb0ff58306c10b6089b0bcd8e882f52b08a70ef3830042caa0c5d0ba2942542d6a1eb504ab87adc19be1e8d0672823a42d5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a83042e821f415ba0ba30471831bacd07085d04cb95a643b2d5a83842e85d8c15ba0ba3051e831bc12460b6315065720e180209490b2a832441522169104d387d1c198e0b870f08822c42e361f1b0af582fac14761efb061d899446cc615d50fea82614157216f8b581c300412921655042e82a4c17aa0c350f1a9400c19220a910b4882f1c134e1f47066382e1c3c224c03290185b1417460add04b187d8c172609c704758336416663cd30bd5857ac1246083b2e085480e452e16c7132887c643df63e4b0b7c5300e10ba1f43043e8761415ba163b05d182fac452e09fb13285400ecffa6ffd3cfe8761ceffa1746b7fec339c2b9e77fd8f0895ff6f7e23638b3fec31742d261d830bc1878bc175e1fe70f088d8e410b60c5b1d21857ac17d6083b0b1d882042d721584bcfed47f419421e1116129c7f618ce5f88a8fec21741526717d1b1c8fd4c18ce176705b38599cf9fa0a5d051e94bf4d5fb0b3304759cbf62da60b92a97ec5eacc5fb0923217ec347477f97cfd84008252410ba0a93056e876f412c6087d0fb197e2411ce0cd905c9823ac15d60b33065982fcc13160a2b0bd5859ac1166168b1e5987e74865209230fd1823142b8a30250fc185b142c8216a91e6987a04105215eb0ee087ca410763a0905fc5c5f610b60a5b3df8857ac3fd649f10b675b9f6ab722092a73ec20043c820a410abc599f6478a0800a33ed7604758d7a7d93288824ab4fb3e33124882afa94fb085d051e824f4e6820922a13ec5a0c3d197c7d85788798c18b21f24a63ec58c4155a70cd3496591f6132e0a152ec65e1f62cca4198ac3ec32843c22216f0f8b5c1f64df61f7ea83ec56c41a2e1f970b2b87b5c3bae1fd7051b8355c18ce0c972fce8235ab77b09b706238585c2cce1e17049b87adcd9aa518caedec5da4a0196dbd8b219de845c3615ab046197cd28b7b49bd0f018b28c169e4ccca4dec94447976166505328351c3e2e0d37229e9a3d4f14976bd8f248217415260b9326f485b4c1a52081336c687e8aa57b1f230b91828f473217cbd8400879241622171105985d2f61802164918828566c2f360a750af58306c13d6087b042087bd413197f3d8410821b2be7b0a6535805bcf6d5621f9ca79ec996419e616f304f982ccc19661eb30bd585cac3dd6492ca99ec30042d26159d0420954d410621ef5061687f4c1339653d8b7a826328a7b172d18a35e4f62caa0c5d06118766c17360beb0ff58246c1ab6097b05038226c81aa0aa91b48832c417ba161d059a8775416fa1d7d0ba18ffac105a0cccae1ec29d471b21fcd0b465d0f61802094926c0899442d7e1efb0afd877ec2bd61feb0b0d85c6c14b60a1b0f58826c410620a311b2459f7618320c430b9c8348c3ff21d78a5eece7e49a2173dd8f96822b413cd63dd842e82b0c140a0c05056e830643af234290b9c5977617260add0f618310c1a4569dd8f2482a4c192a0a5930969b37416660d330f8582a2c3b1608eb341687d14e05a0a0b06598592c3daa1e1504e482e4c3d521ec30b825b37610160c4b0bd5944b42e7164dd84a485954105263cd0fca8350c5c1570dd8b2a85a4c162a1f350eca85e5414f20d5306a18b462aebb1e2529ae85cb4e0da7315366a89beca31a0d3ea9aed5a14aaba0d3f36ae82cb43f7d6d5db98a9b354eabb26fb3346555763d9a4f9d05df878fc2d5a405d04179f3348a3a1eaf044a858c4cf3a6e5d8600831743d62171b044d857ac3fd60cdb05ed828ec3df60d07064387eec2e0e0c7904c28761456422389259685f643e4217c327c482f742fc6168d0f5e82c4a80bb5f9d2b56856dabf3b161105769d7829f3b0aad0bbf95ab48739679d865096d8410160a0b0599832cc11d6164b254e828ba873b429d065096d8410160a0b0599832cc11d6164b254e94a748d3a09b714cb833843bc209eb0bf5857ac3fd6171b0fad820ec2fb666f0a34ecf8bc2c2209eb10c4941b2953b0a9331c68b54aa53b0b370b0887f3a853b165525c08da44bee2171b0f8d8226c193615eb05f587fac18361e9b042d82d6c19b60bdb051d855ec2df60c8704c385a6c1ab608db061d825ec3d0e0b9b0fdd826ec47126c1d063c964743e6a0895228e82cdceee21fcea28ec2854df9a2d52ac8ec595418ba09d52f0e8ac84f6c27d8d2f3682cdabc3b0c010b2a85a4c136e1fcf3e6685abc51da4b2d0ec28fffc130217c305908354c3f121f1506785b076129216550b4987d449dda09b733f6827542e2a0b1506a9820a41462169d1cf99dfb463964fed8be18b92aefdb1dc305719f492cfdb1655054985a4c3e6a68390bf4997b414f216af0afc829641a86173906a98202c19a62824b2f6c3004129216550b4987e5410aa082906a9858741a8608d305548218c89b14eed84a4859542d26159d15909ab649f127d8d3276820a4162a1f35341c971b419f20a790b1885a1410aa7f24b276c595418ba1693051899db413aa171506a985a7410d20d090f7a85a343c5a0c750ee182f72cedb16550f9a971b43f2a0a78b5b6c59542c6a08e505b285b94e35a08770f9b822dc3d6e0a773236856dca0da171b0af5827acad0a09b71f1785fd43d5a41512fb0579b6f99a1737158192cb4acdb1d850f7a82f0c49e6168cad36c217418ba0c5906ac82e1415ba0bc30bee82f72b8db0c01062e857e42df209432296591b62e5a4d1106509c1b4136e41512e465c1b6f31a55f0a836d5eb4136e1f2d2678957c419427d151b48876daaf5b17f50f56956b4166e35c9366a85b842fc22c330596827ac3b6e15eb30d6936b63eb6083b3378556b6f99a173734d6876dc165a77d4b4d6cf604bd9a5cf0b8d6c7fbcad5a176eb0d6c2f6c2fb615eb0ff585c6c2fd62c331ec055ab69e5a171d2d5651ab62f860d52bd56c5b84adc15aad8f248272412e216153256912b41432161916d4822e46392080b0b4a8cf12c95b432d0549512b619720c0b05058582c3e660cb305598562c2c961f7318ff85712de5b0d4d051653cb619e616f30599832cc101608b316098c014d6c1) (ReplayFast.packedGroup 6 0x87d054982e4c589608eb13fe8310cc4e54d73842e951cc2c261e131288985cc7976329306258292c84e61e4ab0b9c792410ba0a932d3982324680e1f230b91828f415a6087d1625569ce133e2659279e833cc64b2627385998b8aa84e70b330f9982acc1a561e6b063594af2a8e71e490549855ac3ad60b6b0bb582ccc3e660cb30559833cc1a561dab04758352c2c96086b066587c8c2e4645b30af68267ca76573b39cd592b02a7670801042e950e44cb274111d228780484660a5d058e8570a8b67329312888f2eab36717850fc282114188a0a450b6a835543eaa0cd53b09978ccc2667f332799856c42f0e085704eb82d5c112e67933c9982ccc2c260d33067982dac3ed60cb30f59878ac11e61f9d2a788c7149d263f1d0f0b82844ac497f3385e382a9caf261e26a799da4cc4a22099f3c998593c2c4e1ff705af8355c3f9e64133b19823ac3dd60ca1131282ccc3d660b730515827ccda217933b2098f82ccf2569338b09855ac166625113a09584ce17ce0ce72bc98279abc671ee505cf95e4c113d763384cf87c9cf0660b73047982ccc3d6608eb0fb589444c46764130b09508ce10ba0add043a831f43fe94c33862e8308c6c460bdd106487a0af06708010f248595410ba4ad30ed882ec42f620cc90f6b8780416020d570b4b9ff8c2d120ce504749474cd3a61e133209823ac15d60b330659876cc2e96172b06b0828342c1a167d049e82b72d3a7156b0599823acc82551d38b09855ac3ad60b330f998762c2b1617250ecb83364701217e90f8c85714132d4ad3b16982bfcaf260cbeb169c2a4cef260b3f0f9f85cfc2d5e56530f319fd4cd5fa085d0bd5859ac2ad61e1321c187e8c147a62fcbfa9c25242caa0a930b629904c11d60aeb0599832cc145617ab0b35855ac2e561f9d0f0985b4c17462c4b1cc887d8c12461def170d8f13412ca1d95066c9fec4604a28ed20588f34c2d5215eb041485c6c40c556538b09855ac3ad60b6b059987ccc19660a8b0ec5823ac2b160c2b0ad5878ac10d61f9d18e28fc74127e1e3f22a091c4c2caa1f450ab785d943e321eb9062c83364164a1deebbc9c9444af272d3b33c9c21741526174b0bd5859ac2ad616130f0985b4c17260aeb065985cacd3260ba3056e8e6442cfa092311998b86ad327085d21c187e8c94fa0a3d1dfe8248afd27085d054982e8c95114e9384008595419ca176504b29f44c16660d330679823ac8926578104c487a24a926081f0fb7827c49c255493aa849ec24905144938bdb8c8943e6e53130eb582dac3e660cb30ac5830ac2b561e2b043587e74638a3f1d2389c217415260b9330098297417464412a989c2a4c2c260b6305c95f44e15260a2b0ab5894442c261e130b6982e4c15d61eeb065987acc116609f32a788c8943e6e1f6305d18b12a9c2715710f405d84e152617f53e09834ac2e560b330659855ac15d625110b0985b4c55257c13928899f8c2ad60b333a09c267c480d54138ac19cf62c82772fd05495104e3c92085d050e8eff43c5209230f1e87f12c0270a930f698f942ffc708010f24876c4176216890b0b55f8e79660988b3f1c25242caa085d0b498584c3c261e630ed198b8c2fca1fe50afb85c7c3f3e165f0427822bc3b9e0ae70f089078c2eca09650b3795a643ddd41e3842e9798c2cde0ba3056e87d8c3dde0cd9065287cec117615eb05f585b6c13f67a7cb171c30042caa0c5d39b1857a43bd20be904a385c5c3e1e1d7704bb85ddc12ce1e1133b19838e3d7240e38b6d87b6c2bd60beb2916830ec162a5160b3b1c595410ba176504b2823dcad320af6b9b1c300412921655042e9a98c3f020a7105eb830dc112e0a9705338e494c2c6176504b28565cad320b96b0b1c2174bcc67a230acb5798e772e1f19059d85cec2bd60beb0f7d87b6c4ca22e18b531c353c2afe1655062e85a4c8d4615a30ed385e9c3fae0c5f069787ebc182e1e1135d1833bc2eca1f19048a828941676173b0af582fac10b61f1b1b1c8e7246b92167f112682efad7471655042e82a4c17460add04b1821f43ec60b930b0f823ac12ca1d95066c8329416661f3b045d826ac2f5615eb05f58248c2e360c5b0b218f1346c7239c90b3f51a8e10ba5d2304138289c2cae0d1f0be782abc3dce306526519e88c12dd4ca38b2a85d943e3209152f9194c8c6c72085b052d857ac3fd616db059d824ecd6455f238b8d87c6c113615eb05f587fac3c76173b04ed9ac8e144a1eb9066c82b12a64739c91ae48337c449a1f5eae91dac0cb90665830ebf9248c19421e1116128761c19ce71fca491c2174e2fa4fc304cf9788cf4461f66af11c2174ac467a230b975d88e14367c8cab11c2174b4461ecf3d11c2e8c5ca15a23a33e9c08ccd0651833a119888e73922ac71d4082a0c3e0616b91cc45d08e10ba682305d182b743ec6564305f75a08e16de224d0eb75c08e2caa1d95066c9fec479a60a830f81942c29f8716c50ef38267c10021e49042e9c70c16220891046385d1c3e32467d1d408249c73920b2734e1828f4127a31c50b2682ccc3d9569c3842e9760c15b971c38b2a8217487060add0bee828f4948653432fa18765419b270c3266182a644c8215eb0b8d85b6c73926431061797604449a082ea661cea043d7239c90b6d830bc2bd62b83109387d0c124570c38b2a87c64122a467d1d409810abe8709490b6787c648cfa3a810f5788934135e16ad04d887ac416a24080a9a1c595418ba61430b6787c64122a467d159f8ea043d5e1eb9170c889343efa09af148085ab4a6296143b3218273c3e32467d1d4082fbc73925643912685fbacc870a9305b182e4c11d60b33297e5290e10021e490b2a82a4c176217b1064b85a5c3e320915233e8ea04c0862b3f0ecb87ae416c60c59124982e4ac08716550eca833643d7216db0f6d8276c2bd60beb0ff5827ac14761efb061d8281c3d764d310f9a50e0e10ba0a5d2ec1c258cdb070a930fd182e4c7c16166ab2c1c59542eca09653f418217414de56990b775460e10ba0ac72b4c87b1afd07))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f7068f8767c2f3e0c5f0ba48573c3f1e0d4524ad87c8c2e466b5b22ed82ccc2e960a2b1f595176e1002085d06998772c2f960d2b056e8e34418fa087d056185a7c141a1f2f3e9587d2c11960ccb0fce87ccc19660ab30426831342b6617f30f35879cc2ed615ad1cc887cc482161e5f067394ca4cf0270ab1c3b87e943e1215f1068c8be12deb71e4905498aeec3bca174924ad85c8c48426b5b842e9756c1666174b0506831f4c0620adcaeadc21741a560add063e828343e967d2b0f9987e7418560a1ca4adc5eacd962086aa8add396c18861f2312888267c680d6e5bb2c6969929cb7525b0bd5831ac16660ab30495894443f3a099f1f8e96992a4b727fd04bf8267cb4c97c5baf79825fc133e1655042e9da2c2f0a1f85042283114148a16d52d15829742fba559b0ee385f1c3f2e0c570afb85c7c3f3e165f04af82b9c3b9e084f045782b94be9a741b068e82adc153e1e9f047496e2aab370d4f27f585c24ae96541b0ed691a6c14ce0b870f7385f9c3b0e1fe7060b8319ce8360d1d3c9593c128d3716550508823a4f9365f1b0ad885e1ce8360d1d2b125f26e18020c5d0b5a826d4104e16570be782abce8360d1d0faf8337cd5560aad2ac687d441a864c44af8ddbfaca6360d11065387a9c3b4e1fa7046385d1c6d660d1d385582c9aa6371655062e85674e8360d1d2ed593eacd836521b0fff85efc10de0b2f2619879fc155a3691250485b643afa177d0b1885c6c701215eb044c855ec2df659250f16821543f2a099ca90dd9e2cd836177f2255952ac105d6c1b862e95e2c2d25741ba17e8cd72a8370c010b2a831742bd21de905f48251c2e2e1f0f0ebb8259c2eee0a1130715bfae3f0e4acaa7f5df7aca7d66beb2fa687adc2cce1e1726f55afae2f0e082726f58761aa7d715b10b2b937ac18cd7deb8b238345cbe9a0936a6f5c5954ced615b5042191bac10ee1fb70b3b829dc2e6e0b37062382b94a6526781068e876dce1560ca125c6858328dd708010f24859541a3a716b3fb58344416220891065387a9c3f4e08c70ba382c9c2c9a0ae5299499e042c6209cb311587ccc19421f4b0b065fdaebe9a7fe30bb9832cc77fa086b142e59dae2caa736b057287e9c146e5f4d0b3b5cdaec2d6716b068e98e2cbe9a1f870f6b8775c146e1697064b85d5c11ae532913cb93a2cd755716b8ed387f5cbe99616b84a48595410ee1fb70b3b829dc2e6e0b370623856dca6526781393583474b255726bad388990cc4d77c6b06188c5aaf8d70c0104a487f44186208293c35822647a12482abc35c5954c24a51610542822143d7209db13a387fac2c661ebb1e3553eae11fe1eff0aff858bc10fe09bf2fc5876bad75773ab0f17992aae7570c5d0b499504cb4e143ab860097aac18b95dab8600825242caa1d8105c08324415221e9104d385e9c10ce0d270fa382e1c2e4e0ae53bc557aae2bd21de905f487c3c3aee0c0f0bbb8583c2c625accb555c5a4c3bbe17df061f87d7c155e0cdf2b85956342f863ceb0b8d552ae185e64abbc4585b3a895767812d38942ac2d7e1eaf3855c58c4c45550abb4968990c135e1fd125048e54c2e061efb04fd89cc4741215eb05f58344c7c6238090b5d8266c19b22088be95c217414561e2b0599832cc1a5608cb182082b72f2571de72c95c595414221db70adb821dc3f6e1eb70b3b829dc2e6e0b37049b8de5c15ca09eb299498e82b4576c4b39a598f2cef961f2733a5588ae129216552d389e9c41162082904a887e54905616db13a3857ac2f865924a415c300454a639530b818320c3bf663290b0d82b6478cd77cb84008792415260bb10fd89ff8c16e60b3304759cbf4ba1563cbaba59b72c2c8e0d1733a55b72e9e9661cb38e59a72c14227ecb04138595cce9569cb86a387c5cce9571cb868887e1cce9561cb8ec38319cce957ecb86008595411d24acb33a58329c3d4e1da70fd38231cd9961746a565c30043dae1dd70feb828dc2d2e0c973665d28246d665a711ca985c0c19061efb0efd857ac2c361e1b04ad85b6c16f60a1b2ff88df14c6514f4b8ee387e5cce95574b954b85952ce970a93154182c74183a0b933f8487e72e6970c0104a4859542f021f810ad8821c418e2178705eb830dc2c6e0a67054b87a5c112e0ae535258284411d21f890acd85e6c2bd60c1b0f7d8576c72a62e19064c8804ad4971e17275282174905254931dad831f445b60cf2b625cd01c10ba0a93058e8b12c17262e1b04758248c16660c7d04a585d2c3fea6341050657e2e155a1f510b189b292ef170aad24b255e2e2b06448ab3c5c7bfc2c5e57250ba756e2efa162796b5c5c20043d0208750fba87fd2c7171655068885e1c2c8e1dc704138329c3d4e1da70fd38231c2e8e0d470ec38249c164e0ae50b189e22ca652334b2745cb2446f2d768bbf0587c9c15ae6c8b254585eac65562bbca545c21743e4617231a6d821f4b4ca0c43266a5b22e152626591356827cc15a62bf8a245d4c943c5d788ba94491504bee25838a445c59543cd226590f0b827cc2dca1eb30f759d044748a5624ab85c30042caa0c5d0f5a826d43ebe17cf05578337c3dce1645263e5f42e14225a70ae85c21742f960d2b1628821b2aa17085d054985d2c11960b330659834ac11d6086b1e6d82b72821733c7042e5f82e15264e0b3705cf71c2f554e0b84008792415261f230b9187c9ccfe6680b279e89ff417621fb1260585cac19660aeb167c5302e10ba5439056e833ac18fa1f330fe5821b2d017085d054982b5c4cb20af319898c964d0d21f3336de82eac14ba37fcb3f9cd36cd7e6172b065999a12d7e70a93167c8792411d616eb059982acc1616094b0ba5820ac14560d0b0fce8287416920b292d328310c7ab24233043c939f457755ef384008792410ba1fe32cd9935cc159216c90b009bdcc2c26156b0eb582dac2ed60b330f99832cc15660d2b0ed5823ac1a96086b066587c8c2e463a453a08950e484660a5d1fe58570adee70a9323b985eac166608eb11e351dce10ba0a930f9185c8c15a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48178bb59d79ae02f177d04505405e3e5a6cbab00bc76946b2d40178f369c1f4bfcf2e77379d5bf9e8fce0d3f0f96932eaafcf1e3f0556824fa8fcf2e77069f5ef9e2fea72a7069682cb42e5a08ad30f358f9ee87a4266a1f3c20043d863d833f94828843ba175e7842e82a4c911224910f0982e4c12c60ad3056e828f41a4561e7b97389944896215fb0ff58296cb5ce1de6ab73c7b54180a1d78a373c3004cb761654ad73c59542e8a36393a1e5cb9e2caa1de70ba2878443d7e58e70fdf5b39e2db609db0af587fac13d6085b044d9d7eab1cf0c012fd38317291cf0801047582bacd0020b3306598246416e608b3111a5dd9e2cd6156b0b098284c10061fa2adb3c31742dea1ef505ee9699c54321efaa1b3c2a2c3b161f450b925b59ee2ce0b330ab59222416561f2b0f9982acc17161e8b30b35c59e15161d8b30b3c7d141649416785b9823cc16661eb30695823ac3ed6249120289fa4c2c255a6786008317414ea0c751e045499eefe20828b133c779c84cf0c01062e87844a8ce56a72fd3820baa8cf406706175919e438e3639042d8296c2bd61feb0b6d85fac2bf621d2a033c930c7e862182afd3d4a24bee245413dd382ee414ea0c7515a45ee9e18020c5d294497dc48a8217b936d385a342dea1ef51e925b69e2caa1fbb3f8087fac3ed2089b3ffa5e69e2e560b6b124890142934f08010f2485cac11560cb30f5985bcc2d664ecd0f405da9e1136758cab53c930c7e86242d2bfe826c414623582a553c82c41a4972a7a63d9a9ec818e178d2c63879b4b14e64e0a653c317454a636230b6d8576c3d7a7198ac53c5954122230cb0ff19fd1c6e2e0ad73efd9609c14860843051783514caf644390b24829242ce257470b6d87b6c13b615db2adc8f98c2bd60beb0ff58306c3fde09eb0f7d8341c190e15bb0f5d87c1c134a238933108768c729a0c010b2a831741526169332e385b743d7a17e30f468334c2fa61ef505c987cd4108208eb060a8310416660bf304c58c67ab04f1655062e834743f7e69c70ef39e71c145e0d4532bd910e42c920a492ba385b6c3db655b91f31857ac17d61efb0683856eccb8e16dd0bee85f8c19a62a0d2d185971e18026ec7062e5e71e142a49c73c635a71e962a1654a4e3c21443b3a56c70ad792a1c2ce259070b245bb1e17ba16f53cea87a32ad8f085d05499d31c51c6083d326382ccc159608eb0ec682e4c2c9a1ec304e58c2c4164574c785499b82c7cfd64c78f658867c550578c7b9dd8bf6ab18f0ad733a55a31e4922080305fe85cac72026f3ca063c2b5cde8d7f479b8b9591c2ca96f47bcc39cc541a3a7346aba3c30042f720bb9044c8326416422de304205cd1ed28e624716129d51cde32667d0ed99e9841765754784a485954b77a5b750ae4830a4bb796947ad32879b4176e09110b2a828bc3d7e1fbf06a2832b4caf67a46ab23d19c470160b3528265e91e2b1a098d063a85bd43dea3b14a923c55b42ced624797ed9585464b20ca128239511c3cda68f4aa23de3d4176d644785dd831ec2bd6161b04f587bec3bb621d2a823dc1f4176e1ebf0fdf87dfcfbf626971b8b91c1c3fde2d53064a82edc3c927d070f5f87efc3efe7dfb134b8dc5c142a47070f6a87fbc152a548704e45e61eabf60911310398264d8f64507068e87afc3f7e1f7f3efd89a5c6e2e47070ff79ce345aa60c952a438aa0a950f171d154185e442e5215f30ef982ccc3e6608730b399f8e2a90f1e490549835242f225f070599829cc18967e3916a9831cc2d2a22a2af83c21cc408a7e390b4a825cc77122d52a383c5954ab7221f33c308292447120c093a8387754a9757d07befd856bc134a6e7d0ff75d41e94620bb904ec9b4c28a0f1de73f0387afab20f159b0bcd857ac183609eb0f7d8576c43a57e078b2a85d14840d6e078f249581c6c5e09c8ab03c20043c920d490f0a85e44fc721ed505988201493756207b04c9f01a840f08e921c65f01e12921655062e83474d8f61ebf0fdf87dfc145e0cad1b8b835147e86443905248aa0c185208290bf892fec2dba16f516f182634f51a0c7b17499945297f73b151d04831d42f723e930ac65f7ee2ede26970fbf5b7ee2f8a76390fe25d7ee6c72758caafdd0bec194224d30f08877ac17d61d7b119798beca5f61e6d06868323490521f430ef383474480e1fbf048e82ccc3c5a0a7305688c8baa5f7321f0fbf58bee3eda54faa17dd25ece71a4cfb304c9054299f77249068e9a3eaa9f71665327dc200c17fa2da52e38937a2d1f716550f5f8779c3f7e5b7b0ba297dc48a82528910e99c3c4d80215af125789bac3fdd5b7b8b2a87afc3bce1fbf0ba287ab4718e4541294497dc4145e70f1050a85dbacaf70bbb063d857ac2c3609eb3a8a525eec1321f7f20bd9c924176d417b8b2a999ec2e8a1e4506a28599c3ada4268b33dc779c3d7e1ead32728e532d4f71e490534859a415ae09c904f987acc3dd63126b63dc2bb43efd4c7b8efe85a0c4ca244b10f7d857ec3bf615eb0ff58586c2b360a5b050d906ece3765bbb0f34825a42c2e1667279e976042b6d5bbba5dd9e1f42c2d4bbb8ab699aeae7770801068e89084148608513aaa85eac12820b33069589c12cb771f19048a87ae419b21ed922c2526ee9cfa3718b8ddc59dc146e1e69398a506ee7ea61f7f215d879b4111a0ad73d5d99aee628e46bbb47a96992f577165504b493cf44cb21de72d4c85d14e87942bbbea087fbc174a4198b65dc2db4e9754cbb84b69bceae9771603379d552ee195a70bb0b7a8578c13b2098d190c8f34ae1770c0113549b4c41082085b053a8a862de777c5b0f528335415aa09550baa87c9c15ae515b12889c0ec133e085d05499b96c590a33792ea087e74efaa6e3b0b918d36c3da63b5b063e9542c17261ff5047582ccc12966340b71dc792410ba17ab0fd5821ac16661f330659821cc3c161f0b06958fc742e160d4b046582b74c6826b8b0ffa825f49cfa0c7d043c85c142b52468cb81dd3444deb62bbb0f248595415261ee50ef282f1c10ae) (ReplayFast.packedGroup 6 0x1eb10b8d857ac3df6472ebf97c300418ba08412c9282b64178625530adc51cbe18ba1ebf0fdf82bd42d1a0a75063a9649417860bdcbe97c300418ba16930b5a826d43dce17cf05578337c3ebe0b5f0b1887d44f8ae0ab10b8d87c6c2bd60beb042d825ec6c720ccd0ba99aaaaf45f640f3e17822d43bee0d1f0aef858fc845f156d30a75f0beec9e502f0eb6990bcb2c2442f1975590be2ada086ea217d491cd05e370521675a0be2ada1ffea417c59543c6a57fca817c5954ca9e1e5f051b827fc3f4e0bff0fff8285c165e086f3567878d42baa1fd53ae7976044ca217bf0f7d857ac2e3639c931675d73e1a3a1e7f0b56858c4739264990b8d87c6c1136178d0af582fac3fd609eb053d855ec3df60c87061d8276c171a091d38845ab3eaffa467d311185efcc59f224d0f3f50b3e2caa0ce504749653ce2fa70cf1328962c4111a1dfb0b5c8586c75027622b867cab1c54a616db0f6d857ac17d609eb068d828ec12365315058682434969e0899184852d3e18020841056c87f441142297104588818c7fa217f10b428be8aca9f0adf12888267ca29d594f92388c34454a629d115895453e3c1e614fb04c966ca829f09490fa88d7242e36208b0f8d5d93e3c9209490b2a9cc5cb62e57173d87878d42baa1fd5067285d9412ca570f348797c3ca41e740f3947826dc2fee0cbf0fe7855bc82ce62d305fe8200c2c46249116d2920a41a56172b0f958207416660cb305598247417e6098b0415828ac2de61e8b1e599a31ccd3272b10f1f824fc51da57e70fa88da448dc2171b0f8d857ac17d60d5b23479b7ec2ce21e2905549499a8d1f1ec5050e85a2418520af1187f5ca3e1002085d05499405c2c060ae90b74827a43c6e0cf73d0b82e4c11d60ceb0f7582ccc3e661eb304c582e2c13e678a8af87d3c3cd42e0abea787c2db43eda09b6ab87c28fc1abe0b6d3a875ec3e962e750f298785e7c18be590ea987d483cda1e590f05479405c197d6d0f84479405c3e7d750f848f828fc1abe48713107954a2b21f510f3487c5bdc3cbe50170f8f5443ea41e740f0f079405c3f9e59b30efe892447e8624c3069582ccc145668c7334c88a0ca8cd520f8f479185ac41f174b066582ccc156608eb0bb5988cae81f1e67280b8279ac81f1655042e82a4c3eba08dd04518328c154616a30ac98764c2b4e17d7041f877fc2cba17ff0bd7824bc102e156d0509855ac3ad60b6b0fb582ccc3e660cb30f59834cc19e61d8b0bf98562c3c5608f32b5887e7411de17650f8c9ebdc117e54f1063b823a470120c59066c8c4caf5ef1e492bfe919f4750239c90edf8c34c14fd42f7bdcb82dfc3efe097f35bb9fddcc1ee1f27040085954133e73770b4087f5cdeee7be6b07bc291c122e7376bfbbc209c2cae7376b7bbc7a9419ca17650b0b8265c3cd21f6d20b39ff8ad6ef1ea70eeb9cdde133e61b70634829a42cd21e6904b482d5411aa0ad5132c833cc15e616f304f982ccc3e660cb30f5985ecc161617ab06398222c2e561eeb393b85cb42f3a0adf0ebf941dc986d7277a3db971dc15be1d7f283b96a62b8ef1655243b822d417be1fdf046f85adc2dce175f0b56922da90ef1d7f3e0b941de2caa1df70547878dc3cce3b270abb8203c19ca1745233e51ede10021655042e8347415be51b70b7487ba43bee088f054785c043c6e1e671d938283c2aee1dd1067285d143c0a622305bb546de49224e14b0dbd0adcbd6d41b7b55b982648d755eb78f079eadc15be60990ab691aeacd6f271b37038b6e2f56f0adf0ab69aade628e0adf395bc9244563268c6b15bc7b0cfe5142b7869682cb42e5a08ad056f875fcc16e16550b6f9a2dc19ca0bb6b45bc5dfcc3cd48b7a6c083394a16f17452c73582de3eda16650f0787924e9ae4c372d9b83524193a68572aeb87b52b66f1e49042e82a4c13925a37281b85a5416c61ed50b0a87854eece6d67059987b4c10e61ff30f0587c2c1a5643670fdc89244911209f121f382dac2eb20cb3052e821acd32e0d22ad1bc2a4ca06e0b93047582bac16660cb30ab585cac11c64888a61bc33cc2de609f30599832cc3d6617ab0ab585cac3dd675e6a81bc7924152643d705fe8200c49222c4b069585cac16660cb30b7983274139215d30b6987b542c2a7766a1ebc792489ae1ed53b6b83524193a55d78f248217415260b93047582bac16660cb304d482dccf89a79a70b4482974138a6d82bb6bd9b5c2c2a2a82b36bc792415260b1d05c9823ac3dd60b330f5982dcceece09f304e4858a43f5a1688ba6bc312c2c9660570f255135e15261e55342b8574c3c920a9305c9823ac19d60aeb0f7582ccc3e660cb30f5982dcc17e60b0b062585eac109679a704f9856543b4609c906149155c17460971247395f8cd0014557842e95e5cdb060a3d069e8348cadce2b630b6f831742d2661e70ad18305c177e167f06778587c1a5e3b9720969b39cbee20b3b159991b9af8af0c01062e85ad4136a1ee70faf85f3c3ea26b751f7c82332d0af1da90f245215e14561e2b04959815e16660cb30559834ac11d60b6b06359d79aaf2f16550bb28259418dd7b9785bf9cc5cb62e571704cf9f65c3d1e0a3f37f35f65e10ba4b172ccb921c42c060bfd040185fdc999a0adcaccbdca5c1a7d69978b218b86c2b5609630f99875ac2c257e97856a8996419e616f304f982ccc19661eb30bd5855ac2e561eeb2f8b5ca5e3e5a1e0f040082174a02e0cb5055a834043e02552929c685d2c11960b330659878ac6e561f9d0baa821947e3a5516af8bc5fdc1abe75e6a78bc2afc3e5a6616ab8bc343c3dbe0b3f280b827fab62f080105409745a962f156d26305cc5e1002088106408589ca02e1fa6ae8bc20042d020d57280b828daaa2f0d5f1395954a42e961f4b04658332c16661f33065982acc11d6170b0f35878ac2ed676bd0fce5985e147e4617aff382afaf42f169505b188f22d42f176d0b3b5285e2d260d5331e689ecac42f0c5d0fbe9c05af82f0cf30b79827cc16660cb30f5985eac2ad6172b0f75855b4ebcd))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0818b5b878dcf7cdc0819b1c9f2330103157f5f807fc06a02e173edf80dadbc12fe099f57807bc06cfba0adcd780e8c043efdcf01869585cac11560b33065987acc14e616f30b598ea6b0e034d11348a8e7e37603165504a2858c4ab1a61ad0b8d831e48421f301a76aacc06131a28212db364c062ceee301a2669185346030b7f056fbf403060308313ff07f4061002085d6c8082ba42dd21e7706228780c14ca5f3d04058582c16660ab30bb5855b42c260d631022764063e4eb100cc80c2b0c3cb20d04d480c306418860b78c480c59543eca23a6d880c2b5d9c01d101842e821ac19660a0b05b5832e411721e130b09834f43cfa2a8ad700c79a42d11ce01a177a10043eda1665226f930dcfffe613f79008353b0c030b730bb9823cc16660cb30f59834ac11d6086b72007c8061002a4010659821ac15d68c015e00b1004600a3d6ede00c34cc2d660b330f59855ac115675e6c600c2dcc11e60b330f59834adc8031f6b3af36900611665cb0e200c26847c7184018ab690dbca9bec8013577916f5500308ad0ef3720061a6216d73bef85fd5c0020a6506a7780062caa7fff2fff823a4176d7fff8f018353abfff44df22de834b4165a1fbf0ebf9d35c986e4e7f06a7904fc176e0ced0b6f85dfc3d7e08010f24825242caa613f06a4830a4eafe0a2f0fa882d14f5de412d2370986b497025f710b8d8226c105215eb0ff5828c41a360b5b051d8321c17364f7f0ff793f7c2c26156b0bb582ccc156608730f0587c2c3b9617cb06958582cd27e15ad0ad787e54b4da5bdf33af822e29eff0c010b2a82e543fe230ff250b87e242d3a171506a1857e417f20a790b6082104730a1dd904505d5fe2cf21e1526df87b542b5e089504ca98bbc3fde67bf2b3f832c413224b3f060c8f4e29cff0b0b3a2f85c2aacff0c0104a4831742d26171b0f8d8226c2bd60beb0ff5827ac10b60b5b0f7d8321c2d360b9b041487fc4942e1f890bc996c7c1082483f1cc295ea419e21e130fec85b1417ba17dd36c159efe12920a3104189e4fc105256e1042d8310414ea5b1f0af59f77c2e363d80a6dfc25242caa09451ce4858c4db4e61ad25c085c6c3e360c9b063c857ac17d60c1b042d82d6c19b60a3b0f1d87cec1a0e0c87048d826ec897e613f27ef830a42c26762d0414831643f2a5bdf0ee092cb2897f0c010b2a831742d261d951320826143b0a098106a8829d417b217c3121482f741aa640d52bef85a342f9a27d8a59fcb12c3cb20ac30bb18584c2ad65bdf0599823d41956157caa9fc796415862619366e5e4fe1462083118b45a4fec5de0c95052c87ee49459613f978787922827f16550b1a82edc1002165506b285e24171216df0f5f97dc47b02171b0f8d857ac17d6091b37ef855ac2ed60b330559834cc2c16483f06208354414ea7ed4a41fc300410821dc1041887bd4b7be0c592bd45bf7e2c264fdf847187fbaefbf5017069f55f7e2caa16930fa982d4c3e695bdf8400855ac2ed60b330559834cc2c162bc8beefc317410b60c5b052d857ac17d61feb0f0d87d6c15b608bb049d857ec2b8217e93c6a9cb7c17320bdd0ede8f2a4526666df84058582c16660ab30695823ac902d72df862e82a4c52320cc50b6e830e4194a1e63374c8584aa9bf78df22de9137e188a0d4ebc6fc34b4165a1f2d04568353c188a1e0305329d35c986e1d7f0b6b85b7c8ebe1de6b3afc2fc4fe79475f8f5f8595418ba6c5f069a823a43ed20b691b1c826dc14ee1db73f808216c18b64b812fb8857ac17d624a30b8d879ec3af67a5f1175831d414ea0bdd2b70875f410620a2d05a682ac2f4bf0c01062e85bd43dea24c904208c5a42e7a38d90fe682ac2d8bf0d3f0ed69a17ae8bf0b330f99834ac11d61fab0eb59d79ad0bf177f0f5f8779c2dbe0bb70400859543f7e7a9f0b1a87f541aca1f652fb88f6043fde176f0b8d8238c2bd616130abd85bec2ad60b3306998772c2f9608eb0ad692a74145e7e9f0620977543d02157505f8821b2fd3f0c01270f821042b121ef50bf89053cdc3e5010bd4fc2a4c853e511f0ff78238c2c263dc70ab550a7e3c921655041a82514168a15af051798bbc3fde709f270f955d418522f0eb84fc252414ea0d512e8f87fc4b63e74bd0b248566c2bd6085b0f7d9e4f410515b1f8549859c43ee2176f0ff4828543daa6801199d5747e129277ef340f8292416e215eb05cd8216c3fd60829044d828c41961511f96c5828c41062316938ec8e12adc3f094d299e5387e18021655062e9007c10821ef504189a07c2bd60d1b0f7d9507c2c6a424d36d39885c151a08bd05ee5507e1492179b060d821ecc3de098cb40fc59542e36159b1ec0858d41491401f8b2a827acbee215eb0b1a8b0a2efdf0c010b2a831741092159b0ecd82e6c2f3615eb05f587fac183609eb0f7d8246c1136087b1ec08928c2c6a61ef0b7a87bd417ba084106a890352c3df0c01062e82a34117a0a7505ee821043efa0831173451bbe89ea1654bd77c5954168a692cb577c3114148a0d66b977c2a4c45460b8ab177df334d3b942ef8634879a412d216d5132c9d5bc19e616f304f9879b42f3a0b33065987accb53217ab0b9587bac594651b7102c96b644d5a1f432b8585b5ceeb25246b5b7c78e42dae456eb9b7c2914115a52a8b1b7d66ccb4c9436f8b969cadcb3663146b6b7cc51c90ae68c6bab7c2b542daa4c37132c515be85ee17850fc282114148a16d506aa87d5419aa7a2f069682cb42e5a1f2d3e978779c145e0d3f0b2a831742d2672af3ed787ebc3d5e09af241798f9ce87a1f5136d394a24bee235c930d6824d42baa1fd506728928c2e361f1b044d829e42bd60beb0ff58321c130e0c3b047d85be42bf24909064c8350caeaa0bdcbed7d32bc2caa177f2167920bcc7ce743d35ea857543f7e0c5d0ace858c47392171b044d857ac3fd609eb0f7d8276c11f67f2f0f76825447342098d0b3a8e3cae55f0c5d0b498560c3b060b830adf8e8e418fd4caf8bbf85954905e6bd531f39d0f42baa70af0b1887efae15f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bb11c4aeb8413aa0b150b8a8245410520d532776828c42d3a08690b049dfb46395bae18600825242caa16930f9a9a0e4c9ba5c6d0ae49c37413320a550420820cc18668300fe70c59542d26e4e104ea821543b2a64dd06a993bb42c3a0c6306a18234bc9c309490b2a85a4c3e6a0b150b8a8245410520d53277685a742f861ee305196c3862cf2f3a105cea918418ca0ad704008595410ba0c5d0b498779d26c20ae90b7487ba4101e0a0f05bb858c4128a4b8136d3bad84112a986161b08da43d6c345a10b9c8788cfd9a1ed50ebc88c24149593618f5f87efc15be9960e1b0eec04dcba171b0f8d8326c2f860bc30af582fac18360bdd06438990412f609bb063a8354c1aa2168d2bef85f3419999961d730a458449327ecd0f6a8592c19661d6d5200645863c920a93069585cac16660cb3062585bcc15d68bc10f6a6b9863c9208950f2aa89843c462499069585cac11560b33065987acc2f660b7305858242c2d6608791802875e42ef208190528828a44a71a2618b2a856bc128a163125c09b69d30c21d6d372ea90041966164b043582bad1f42e461f01085dbb48c31de70b2aa7e85e9421db767d0826bb30c31655062e8d8e416d2085b062d8596c2bd60beb060d85c6c2c761fdb0558831e4acda3168cfd0c59542b6e1eaf67d0c25146ef18fa1862e91bbd7602171b0f8d87d0c178615eb05f58348c17ba26410bfd87e0c18ea8aa0e5d0c599cefa21f66f9d0e1c8565421de77f50879a418ca0adf6cd082b5cfd9adda1842e87b5463920c4b05258592c3c961e59059987ccc19660ab3069585c2c14160c6b7780766863caa99a184ca82a4c172608eb057582ccc1966080b058585eac2e5667dd5750a4083fd431ebf7a5087efbbd431655059a85cd46d21aea18549825543d2a099505c98b12c11d60ceb0f2c82ccc3e66080b06398222c2e7208b90f3c91a3532018aa1853182e642b79b2a18ffe8280d01421de75e508235c2eaee0c10b0b6f2863d7e8ca1132c85bcc1966172b13a5632876942f4a1f06082edb69431655042e8237c3b6e0add057689a5c11d20d2b0f959b6d416de0b330559859242f4a0a150ff49f33413161e8b0b388fdf301431e69063282b5c15be1e49042e82a4c15ba0d2b0b9582ccc19660c4b0b7982bad1782d7c0c390c200410ba0ae90b7487ba42e02080f0f338283d4c42e0c10f1b83194db0243890f118288d1a420b33043987c2c120a0d050f4a877431a4317b30585875e43c2a78f0ca90c20042caa085d0efe8ac843df615fb0efd857ac3fd6161b0b8d8566c14b60a1b4d1082ba42dd21ee90b7b8203c3cce0a0f25c08d8e4128a0b77531085ce4db0215a50f1b833dc15da7d40d310c2a4c10160b330f85823acc56e0b92cd10c79242caa0a9379e082b7dd04209e50af2877942f2e1749064f8339c2d3e0cb725c0b02043cd20c6504a28573c652631c90f978312c2c961e590599832cc44920d330505820645825e821856bbc0835043085d0549954fccbb9f02185db879a418cac020c810d8f741a45e0218549828546eddc0218ef38d8e581021d6d5200832cc2de6164b0575828bd8f82b7c1cbe0b5f074f821ed4cbe0c792517820a92d3e0cccec1525c7c1dde085afc8dde1eaedde0c5954eb1a09450ad77af063c920a932926a2f063c2a25f8f9e0c5c2415da3f534480829242c927d410578859c46a96b1c1052b8247c2dce08df0f37827bd810246ef05e7832bc142a1fe9064a829642e72080b050582ccc19660cf30b25899643da9b1c18ef3820043c92165560408267c644209454b6085ec4a0fa1d970b4b8265c142a0c95052c92a9cbb1996c1ea60b2b0416669ac104e785b3c192a0a5916f266b07f9821fef3e66856bb9583080b0625826ac2f56dcc17e60828543daa1fef064a856bbf9830c6f34ee85cbbb9831ecf04e785b3c14b217390b0c895642c860d22ea60c2d544cb20cf30b7987bcc16660cb305598202c1616098b045985a2c1a16d0c173a0828bba1830c6f309685cbbc1830c010b2a82bb411d2f301598097d84db6a74bd0ba882eec14920b710658857ac12422952f3a0c2854eb99a7418b2a878e415ca16830abfaf1042f1a097f0400879242caa0a935320a35042f0a17450f22b61042e221f1105648569c3b0e08c704b4a0104f9798d41cb20834c43d5a6ce725949919c17720c5974a08267d30821f85042285b3bd28308010f2482204190217110f88822442b4eaa410ba38231c108a09c3068287c2c11160c8b059987ccc3d6617ab05958572c470596418f93b4e05b081a641869682cb4115ac2415520bc9042f0a084531336a9062caa1d87285b82c9be483099f7120b3204a16e1654f120c283c11be7be6e120c5954102e50b7053f6f1062caaef810bc285d143c8a25116a2085cb4115a15e6ea20ee10412d208170f3385b9c3b0e0ce739536e107d082d84184cfa610616fe9780f420c20043c920a93058885c443e220ac90ad38761c118e0b314020c29cc16661f0b0475a7e067b060b92f7c0f6e041a5afb8105bf87c9c12fe099f4bc0c2b7c3c1e72a6d3c0c211c2f6e0cb770407ee06148a5fd50ef376e06133ed18104bfbe60416fead8146c0a4e05a7030a450ef364e07bb029d8141c0b0e0615be72a6c1c0c761cf97a309b18e2776061a3a0a0ecec0c237c164e72a6d6c0c2cb42e5a16bec6c0f72043f0a084538be828bc2b5e5a7115298b2c58101f9818634879a412d216d57a40bc60418ee3779040b7c607c10237796640746063d9a097f50c078606146256e0d0c0c2dfd35021e6d6e4087e14108a0a4538be8779c6c727f8906578231c16ee1eaf0b4b85b3c2e5a5a710f5882b4410622e02cd40f0a05b9021f8504229c5f46c727f891ead85b3d2902657b329e70a07b9021f850422829153901dc818f93b42033903176764409911cca79cc818b738799cf7cdf48192e38761c56f20846ca40c7e14108a0a4538beb22046c727f890b67969c47412354160407220616ce176732bd9329c2b19d0818f0782b7cf7cd) (ReplayFast.packedGroup 6 0x1e2705a382e1c11d25c82f5d8c59556562d5b10b72a36c5bb6283b16d588333c197e1683549860ec63bbe0a4f66d882d7bbb6309490fe48225c16aecdb18b41a82c31b630c570b8f8597dcb61d5b1c040b7d4412bde5b18600825242caa0c5d0b498308c3fc616e56d5882f94102a1f9f06298227c109e0ae70ee7822bc15da168304749491454a62ea327949641c2c9216db0f6d87f442bd60beb1eb1827ac140e16dd042082d0c5eb1dab1d55887cfdd563173f40986aac62afea0b1409885a0c3e9db2b18efeb8ac42afea0b0f158c3004129216550b4982f94102a0c570b8f87e7c2cbe089f042782b9c3b9e08af0672823a4b20e2a531d6385b6c153e15eb395b827ac12be2ea3057687f442c920841066085b0472c5a0b186008595418ba80810ff185b9552628d310b5a87ad42fbe15dd052787b9c16be2dc7141987a3411d21dad0f1282eec10f60c7b0af58306c2c360d07064385e6c3e0e1ddb11c482924177208930578831643cc617e30f928334ce5dd8d318600825242caae9310438831c417ae0897053382d5c11d20aed221c87e23d2631d7f40986a4c618ba16930eee8268c186e0ccf065f82bb464c5a1318bfa8240cde758131e01882b7d7c63e5d1226fab8c43fc645bcd718f50c59c63c631069fbd8c62caac9510f52823942dca0b656da8718c619420d4f0b2a934444932e3010ffe8280c3bfa0d2b0b9582ccc19660c4b051585bcc15d626fb379e93d6467de08e50b7282d943e6e08b71dad92a747b85d431df8082b3c157e0ca126888926526020d2b0b95822ac2c220b33065987acc142e0a73051585bcc2d667ef10fce700c63c72d9d152e8afc0419420adf72e8a9f449e2e72a70f08824443d4a5f0139b7859db4fa3b5d1131299aece56e249166e8834ac1656172b04558b6e4e54e0b330f99832cc3d662dc30f52829cc16160c4b063985bcc15d616b3335b737467c6e5a7d15389e1c36ba31665398a9b5bcc9f5e5d18bfa97f9b4ba316550572ae7442feac380dce8c2b7cdfcdd9d18b2a85e143f0a084505228335561a21fe30572a9b45ada2ded14568a07463f9e16af57688279bbda316e705e7832bd5da367812994a3b46b4e270ab4b68add43ada317f553a065b461292626b0b2a69b461942aad1183b85b9c90521e110b11983341abdaad1f96885fd515a32e773e2d7cb464c4a341f0b2a87f3c2d5e09e71bcb99e04a65209eb0ef585fac10360a1b0af582fac3fd60c1b0b0d85b6c107616bb045d82a1c1a761dfb11c48e54ce7e20cc5300b88ced9ea21deed868efc041942ff5140688285c3c22520ec068e7d45bea1ff51ab87878442dcddf51a1b798dbb3ea316030b11920a44c49cf5185788765466b5f75198498d5236ea30c230ace87ac41162264304a8826b462c6482adda8e9d042feddb5185db8792415268b510af6bb54316a315c70bcb8247c10be1f8f0622b70446525c351869585cac16660cb3062582bac9539ed51856f8353c188a0b7f056b87c9ce35a9551924c834ac11560b330f5982dcc2d66c401180285c74934e0988e4a8c25fd22a20d4ef8a8db69cbee24b813db064546188a0b7f50a8f84455b221e0f4d28879a412d2099f383e87c9c15be9651056b89964d3324f3ccb28fe944eeb20c970633949142eadfa51859b8599ced0a15b6cd28c267c15ae1f27056fbc94314a31d6d3a947c947b3228391137da8e4527220bb76248af1443bfadc50de28f3145b8a34d111cfc834ccc34a08b2e628c200418021e49124c8ef0c1a56172b045587afc16660cb30f59829cc2de616b30f9885cc413220a2f0fdf8926c195a09c9480885644177617bb0fdd821ec18f61e810af582fac3fd60c1b0b0d877043da209eb042d82f6c190e0d5b046d830ec3d0e1ebb0bcd821042b5e3f5311c48e8a568219391c380b3c044931a3919d919f45497b9839185db82bb41a3a1de705179d7843f7dad918f07b6c4533221e6942c88571c2f2e091f19498ea6499318591856b87c9c15bed991b6669cc533323099f056fbec456e22c69170c88585c538ec4916a48786475d2226fb5f488211d89220ac6df48c9965da222c855a4894d835d230a150ff4b5a444df6fa9105db75a4610021e49058887c442af1c6918585a5c442e15fa918b2aa224519221dfd124c834ac2e561f2b0599832cc15660c4b057587a2c953a08c52ec68d82c2ce21da31629859242e6a3266c648cb214d2c2b4919cfc9d51ba92308010f24876c42f62647ce248c9a5c96422b210f7d857ec2bd61feb0acd8296c5d2d889184008792418d208d5132c876c42f625d8d04cb8a05c96422b210f7d857ec2bd61feb0acd8296d6221b71184c58562d2e230b330f99834ac11d61fab119c7ec462de64999192c76c4615aa0c650ad285e959222f5115188af4442dde0cb72252829bb462325c7042387b1cfe420ac6de88f94441a62755d7688c77f4176e0aed134b85dbbea23161704cb8765c538e7f20f288ee4443bfa2499069c8b6e59741b91196429344473f2166705769d51b922316b70f379129413ddb1118b0b8265c538e8900f088c34b4165a172d045687c9df821be118549ad8441656172b0f99832cc11160aeb4fc06d84615262499650887954132aea11062182e4c58960ceb1ba4a6403d42317791458a40839423085d2a9f82b7552020b0b0b8582ccc3e6608eb0fd5aa083f823952104cfbd043b8230c4b0b2582ccc19660d2b124ca9003e823b0e160086d0462caa1645620882754cbda6838e208c3004129216550b4987cd4162a17151bc2820a44ea60d5304c0824c49fd990118ac68263418ea5b66e008ff7843bce16550f5f856bc3f7e0a2f04a292e04db4e16310fa8981849ee20ab130d691b842e361f1b064d857ac17d60c1b0f4d82d6c2af616fb06438261c11b6097b0f43826ec4712fce0fef0c5fe43bce1fbf0f5f828bc129216550b4982d143ea24b812fb89b69ccee261ad1b4891b8414f2171b0f8d8326c2bd60beb060d87a6c16b60cbb0abd85bec190e0987046d830ec12f6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8470f5b878dc196e17b7049bbb623885325115c14610a615be1e0f50986e0a6133ea829056f8783cbfcda8298bb6878dc2d6e0cb737f36c0a7719217f50f96adf25d7920ce90b238345c13ee0bf70b8785a3c12eee4f1050885db4126db7c98f728771c3f2e1ef7058f82e7c14be084f7278828442eda0ab6f5e4e732415c20be10508a5725c792083f0b7fba723c7939dc9045a877dc1a3e15df0f5b85db568e19dc9f4e4827b4194e1ed705878767c13bec1c90fdb657261a221f870f2382f1c184e0aa705d38311c2edae4f0f4e4fdb25039215b10bc382c5c10ae1e5704eb820dc3c2ec1c98bb6a51c303930c010420827ac2fd615eb0ff585c6c14b636396d647db2611461da70feb82a3c18be1fdf057f829dc2edae470dd64c33fcae2ddac984b689444133e1f27042ebf3243eba17d7063b85ebc125e674d068e89e5c14fdfcc98ebf8783c15aed9d0ce64c75fc149e0c4f0f3b8333c3e2e0d4705a782d1c119e08970ba787e3c12dabe30dc64d41c4994a0a4f0627879dc12ee084f0f8b8351c169e164f0ec78563c168e08970ba787e3c5a5e36931619827ac2fd615eb0ff585c6c14b636390eb6a51c4165a172d04a789e5c3c9ddb498b6fbf5242b621ed759a4bc5243cc29548d9a4c59543c72166104b08585c1aae16e564a87f527aa921e390b30825842dae157f0b2a834fd92a216e505db75527b292f148caa4c7925b29215b1046487b5c2faef2490b0b76526ba8216b30f59822ad1291c949a21c8d04b12930b7f5d247c5278292de49041b820fc117ed6d10467705262b62165706abb5b443e2dde498b6f85b5c133e16556b2482b954e82173f5d04759262caa174f67d88593d92a216e51b517e92612fe9a48dd24cf8cc12daf070cd24c7c9c16fe1e0f6524c267c15aed248f924c5955f4121f16e924f2e2415bef0490487a712384931655057283394131e1f6d049b671262caab449057283395cde21d6d29236d1270892e6f15224855b4159da449a6888780c3efd84498b2a85b94176e1e49177f827242de60d4f06599fa63e09308a76fc4879b4121e16df0acf85dfc2afe1d7f0b6ba04c3bf13177f0acf8243c2dbe157f5dc4878e499e24d110efe8780c3afe0d3f0b6bb6e243efdbb898b6ba6e23b71333ef64a866e263afeba0906a76ae2774120acee5c4c79241a921e4919d98f37414e59389fec4828fd01020b6d04888357bfb131fe304b68357c1222d6d0f6c4c31a43cd20969056a82b7dab11b589cf048357bab1309490b2a85a4d9c121e397344a92242fca08150fcb82b9c4cb20cf30b79827cdf6220b33065987acc3b9e17ab0b9587bac168a24991d2293cf44d5a5ad90f4f82a7c3e8608af0b189b043cd1309490b2a85a4c3bda1fed0f6b85f9c4cb20cf30b79827cdf6220b33065987acc2c5e17ab0b9587bac168a24991d2293cf43e465ad9043f826fc3f061daf055687d44159a23ab13cb69227be1217a70feb830dc14ee2659067985bcc16660cb3040585eac1166172b124c93cf43e46559906508e6ad52128080ef84c30041292165564848996419e616f304f9bec4416660cb30f598202c2f5608b30b9587bac49323a45279e89ab43e465ad90fa187e0cab320ca11cd5875fdf2120c91054885a443c4e0b87066385c9c3e8e16451ce485c6c3e3615eb05f5828ec18763bc4fc84e02049116a90904db89bedf4a1a9099ba99dd63921315b10fc38775c2c2e0c676084a02042c225d16e084c59543fc616e5770485fd53c13161148a87b8261aaeae0984b6a84c39c1316556d04856c43f0e1f970f6b8775c3fae1f170b0bbe82619caba09bdf39bf9bb4132659067985bcc13e60b33065987acc2f56172b0f758567da81216a70aeb823fc3dfe1fb70bf385d3c142280810ff1b5b45cbe2173eea04c5955cbe2ddf11553ac025010217a70f138219c168e0b87124885d14b5b232592e416c026180209490b2a87f8c2dcad7f17df8821c418e20bd7044b8299c16ae1f890b4185d1415da64c0ebf8c5e9c199e0cbf0b4182bb47d8a7714fdf8c229d47e2178d279e8fb143bfa6fe70576b8fc43e9e1fe734e3831fbc7e3bc4164a868fc63afefdf105769005bfbe377596b689bf9bbbe3165506238785c14ee0877069b826dc6a5ea7810572a0203cbe3096d72e8697c616be2dc70b41909f443ce0bbb043d831ec2bd60c1b0b0d8321c2f361f070eed88e242c920c93170c859c43b463efeef78c5b7c2afe177f0ebfb00c39de30b070b83857ac3fd609eb042d9da9bcde3c6f120db8257b8de38af172e8a6bc43c4ec2f16a7866bc70102c2f105ab82d7d90e18af1a2de8219c3ffe163705ff857fc2c7ebe30e178c2445e9e28cf15ae887ffc2c6e0bff0aff858fd80618cf18f5bac1c3e9e308675ae88311ba9e3808120db8219bc9e30c01062e85e143f0a08450622829141aaa0cd54bb8857a43bd20be904a385c5c2bee1f0f04b385ddc12ee1d776bb8bbdc5cba22762f7b8c59542b721eb90efe82b95bea2098eebb8d038c2ca99771f7d8b09c42dbefb70e3b8c7ab48502168cfdb8c25242caa16930453be5c417ca0815062b87e7c2cbe084f05738773c115ee5d1044fb75c415ca9d70eeb8fb5c53ae3422f04af7b5c618021fe30b418ba8c9e522a530fe885b6c2bd609eb0420822647491f971c04087f8d9f62e5d178b88595560e20ae558b87c5c616aec870d8b8c5a0c2efe157f0b6b831742d26a7410ec185e0c3fce1e2f05d78b71474860c1f1b1c9805d0ce215bf0f568d724d9ce5064c338c200514a20a2b0f1582ccc19660d330bb9888cc2c821e810ee08a9547392224d063f709c61942a0715a38a51c4168e0b8706238784490521e270b11bc1c368e30a4f72e88c19328e3cfb17238ec1c49052162378388e49590e21e110bf387f9c182e8130e438c7cfc197eeab0f838c5fd4de75b071853b8785c10ee1fb76018681c6109e0ae7055b878449052089f0b119bcebdf63170972e8b5ec39f630ccf0fa78225c2e9ebe30ebd8c30042caa2aa775d882e042f4e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb050d857ac17d61feb0b0d85c6c3eb6083b0b5d82fec15b6163b040382a1c3bf623891590b6e643cda0d0d0f86be16555321d7f063c82edc15ae95515200832cc2de6164b0575828bc2caa16930ebfadf05c042176f0ad78ed75c8b1d4598b2c879647951e4598eca87cd43b0a0d1523567e1663afebf99063c82edc15ae95515200832cc2de60aeb051787fbdd78216550ebf856bc76bafb98dfccc595418ba16930ebf87d44cde2091518cb89e5c3e6a3b1b05ee820e4106617d30afe7ee66b9e2dce9399676e663afe4b217ba882b5ccde264e119f7b8e64116e439d0f9b78e6748020cb30b2582badc8c209cf33ce87b3b3b330cb70eb6a2d435b331655047282d95a3321797062f8ca4c196e16ef0537a2d441896164b0f3682ccc1966b4e906958282c194224992db0746662efe1d7f056b9adb44932de990f36bba65ec61de998ebfad3a5dd3317e1161985b8413d615eb0b8d87d6c107666f10ff7828bd86a2176efd4cc5954168a09450ba3af844118daa998fa88cd2ce1bae180f94cc59543c6a1f6905b4a66a42fc27aace14cc2dfdd9320b3f04db87c7c2feeac98f64cc7cb55851ac99f974afca3993316550b84823a42dca0b7f0f93831742d2625115e8c8584415dab2e90f518268c3fae0a8f062f87f7cb26a9ce9404c877f42d069f190667602661802d6e904c6829d45d659f198b2a875fd3632171b044d857ac3fd6085b05cd85c1cfa8223a70b898587c19de0b352bae66c66f5dedea12377834bc2e261faf05838221cc5de15eb0b0d8587c10b61f9b3ea06f4663c1e099f5ce86746618d20a690b34879a411aa097f6a8c6d4672a32bac8ea8cc267dca3195198b08a0203ca331655042e82a4c3afeac190f36b28643eba08dd04518328c154616a30ad385f5c18ee3161067985bcc16660cb304c5855ac11660a130bff8c94c15da08bf0f96993c4119e3ad70ba294a2472a65f71367385ee481e217e90ee2823bb943308016cf487f8d0432088106408971c2c4e1f2d72e86086738320aed45748245c4e4d9c19e61487cb44df5ac19da0cb67a43fc61f2765f46d06610ba0a930fae8237411460ca3055185a8c2b4e17d7063b8c58419e616f30599832cc1016098b0ba5855ac11669fe90bffa020418261e031d6b67fa62caa1fe30b72acba4117e1f2d73f48915c12da73b2f3f4c59543afe08cf1d6b85d14a51244391ca985924502e3672e5f4c20043c921655042eb57a415d216e9048b82a3c3c6e09c90b72833cd65d20b330bd98202c1616d2e9122b85ce3abd3ed890f96834fc176e16550b0885b9573d3177f4cd4767a63c9280810650a7ba42c220a11398b96c5c13920cf305998202c8712ed890f9685e74fd2e0abecf74f30a43c6e08470b3b8585c2d6eb6e98bce9d5bbadd31655062e85a4c2dca16115974856343d4609a34e7466ba789522d2f6ef88b29d33518ae9f6c4bcba63e5aa4a8d974c58453351d2e98b2a875fc151e3b270f3b8c55c2aee17453e52773a63f2a3168ce74c595410f66da7060d82cd43e0e1712da74c59543afea1510b1abc54349d316df0bbfb63a5010216112923763a63fc60bb77474c59542c2216e55d54623a6115aca490650bbaa3a1d31d7f63b4b5da43bce08ad0b6fb29241942177f7ea467da63afe08ad0b6fb29257e520ca1053bbf523aed30a174040822b41942ca48e3b4c7f8db2021e030650aa0049a219b69840087db548028601688099b7c196609890f44822e419720aeb0ba08588578021e80eeb4c30042caa0c5d0bc287e14108a0c450522835543eaa0cd56b34833a42bd21de905f48251c2e2e09f70f87825dc12ce17770ebbb5dc5fcd21ff70f96b10a419ca541aff34c59542fea1e110f5c878d419cac249579482cb42e5a43aaeb34c5b5c133e1e0f056f8229c2caaec6904138329c3b4e0d470ec38231c2e8e9269398b82b95c4d192698ebfb58a3c4d31d7f0b139cc5c3e5ab82933c094ca414228ed0f634e51a41942b02906338d07ce7baff2904f3651a62caa80810ff1be1a415ca0d4efc34c31742d26cfa90eee8268c3ca61fd70667834bdff520cbf0f96b93c57e521e6d5c548c98bff53cf290b41879b5c9e20b2d0b96971939f530c010b2a831743afec9a90b5a87ad42cae1ddf052787b9c2f9eb9a90bfa85a0d8ee21f5f0b96b93c57e521e6d0f5b909f4472608e905dd821ec18f6a5f10af58306c2c36098b064385e6c3e0e1ddb059988e2414920bb90ec59f1f41125b9a985af87cb5fe5199a98ebf85fd5ada2c950e4d4fcaa41a9d89a98f96bd2a3e3530c4548d4a86a42c4d91a9e7548355d43531f2d5704706a748020cb30b7982bad2f8299a16ed07baa701021fe3555473aa6ad0a0d3ec754c7cb412da8428db54c56c42f0e0b17042b8795c112e0b57062295a13755317f50ebf85b5c2afec950d554c75fd1551caa98b6bbcaa31553db4965247caa62b3ed2a8d954f93c5cde1d2a98ebfa02043fc6d6d15a5487cb55852097f04cf875fc3c1ef4a90fe3a4e25f251f4a984b697f9b69531d7f5da882cfc3e3ea4a986af9bf9b89531655057285b941a6db8a9d454830dc199ecf2922086a2a7115208a74854622a612921d7f0fe4b2524112d90a986a7875fdada2096d117fa0743fe53096d72786fca62e12ac290acf875b55e53090f7d9473ca62caa0c5d0b498268c2f4e0c170f08a020415ca168319317eca63e4e08010f24b24a43c720c450b6fbe4a5ea520bb10fd88585c18ca7fe305b985dcc16660cb30be5834ac3b5608eb043589264a199f5298ebfa2bc5c6021fe30623829dc3c2e1fb767187e4a63afe0c27052b8795c13be1fdf4098724a63afe8129045a8309c14ae1e5704ef87f7d80620c4ec094c75fd4c520a4572788319c2b621f870b2b87f5c3e2e0d576b14c784501021fe36b68698a62dbe9c290453820043c9216550ebfb70a5785215b10ed882ec43dae1fd70b0b9ca9c3d4a0ae55700a1804146dbc298b6bb7bc3b8531f1767d8670a63c4e0d5778b86b0a62feac428e614c79a42daa) (ReplayFast.packedGroup 5 0x1626c9dce76e4165a172d0f9687c7c3c7e093f410cab0633b73d5897adc87c7b5b730d0f059fa36e63e5af5b984b69f16b6b731ecd0556b66e32b7325110f07a3aa43e3e0d5f78d47e6e6554eb4a90b27766e62f1a9f390f5282b5412fef1b8c4dce49a4169df1b984cf82b7c3e4e0b7f0f07875fdc172c6b90b8483194dfceaeb90fffaae235d730c5d0b49a9ae5e5321ea304d18333c2d0639acd35cf7765aeb1c6b9cc5ca2ae595726fe70bfaacba535d21683066772ae7d932ddf0c55cc75fc2b4a17a578d485fd5b9720a770f9ba66a4586626fb2590772e62caa0c5d0b49823a42c22b2e905768268c2b4622190b0f83024a23e681f0eea857ac3e760aa4cc5cc75fd01020a370fff859dc1942ab890b08933c4157de0b98ff1829942cca80816f9c85fd4a02ddf399553b77c33e739d1965eca0204194297d90bfa878442c222c330b70827ac3bd617eb0af582fac3fd6171b041d858ec14b617db1b1cb38e53c7283390bdb8211c2d6ed638c19cc792415261f6d0af68200415bee63904408569c10021e490b2a875fdcc720b110b8887c441a8efa990f01b4404cdbe0cb9045c85fa418b2d8390b2a875fc18f217475f088231c2c625cf16e74826133c7309ff051f87e9dac71ce398b7b832dc3cbe1f6d45a8758e7cc721d6d5274798e61002085d0549b70e411ba0ca3055185f5c2ffe08cf063b8284c3c06156b0bb587dac16660ab30f59834cc2c1608f32e60770e62caa1d7f4feca3f643c6e352f0b3b8780da20266df065c822e42fd20c59641c82d15b0731f5113cba7d64122a235ae41cc59543afe0c79059b830641032d45916d485cdc116e09450b188765413099fd9840082a04146e86012c3e63f66683e1e0f4aa8a6da43efd97d9856fb1f641422c298e3ecc2dfcb62e73170f07aaf64159e50170b276af6699e20d3ee5ecc7f8d9932c2990bfa87c9d47b2177f794c68f6616fe0adf0f07a5d65beb2ddd986008595418ba16930611875fc3d4609a30ad187b7413ba1f9305298333c15ca17450b4187844c35a5f711b489b39d9de26da70ed685c6c3e3617b905dc82c4c2bd60beb0bea828d43d360cdb051d87cec2af616fb0b0385a6c11b60c3b0b9d825ec15f60a07716c87d4454aa08310f9082b642d1a0a7904119bcb42bf1e2d98600825241846159d0ebf831e42e8694d90420b436413820d51055285b3466320908ca6cc300412920c230ace875fc130208310f9082b6410b208230b12878b411e215c904ce743661802084113ec858e413825c3d0ec285f342d19df59c9348353b3eb31d7f0bf08b0cc2dc209eb0af585c6c9b59d7599a0fa66a32eb316550f1cbe564166a163505a2825153b32251105db82b5d26b21e6d4aa8828bd835215aec9acee7a43afe0ca11619827ac143615eb0b0d82c1c3bf61d6d52aca556496422b217ba8b8e632ab30c5d20f085a4b4ab31d7f0efe9d40467ddf9598f2482a4cc35a15ed56cca76642efe1d7f4cd4832842fc22c330b70827ac3bd6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f09044b7cbe63fc6808159548584416da0b56d17cf85e501020ca15a7c85e143f0a08450622829142daa0cd55814bb9e369f31e0f507c87f1c123e1edf04ef828fd11f20b2d0b96822b411be175f5adc85b9b11f3ed896524be4a42dce0b6d0b088357b41f3fb7904ff8797c2bfe0a370fd3b5de5db12e6f16bb4879b414227e61056775de6165a172d0456879fc2f7eb5b9050b7ede7daf20d315a8c858441422690f398b96c5ca02eff010b27b82e43c069d79069682cb42e5a093f4f9c878fb3af3ed89366a7b5e79af2d17905f3735e7f2f21f2d045689894554e0ce706338761c2fceb6e968747e5e762f20ce706338761c2fce740f76c482445a1d23692d8bcc25a5f491d17984b4822b5f491e1798b2a87f8c2dca177f5a3cbb9e43c1efc79673c7b9e6148a0be7523c739e615be2511733c822b4e7ba2b6f4cd4799e63c92ca7905648761c12d2fa490650a66a5e352caa906a3729e7a4f20ce7493ca41e41acdd27984b4a31e324f3ed8978d4a66a41942fa490ef37f1e613da0ca704ef85f9d48f209690456a31e794920ca155546d1e62caa0d310474855fd88f1a4798b6ab75a388f3b2e9503cbe6e5d0f216d504bfb75a3d0f31e0f056fac1e43f1e0b4f44d46c1e612fe1f27483cc75fc133eba08d03cc21743afe1e390622a56e414d21669046a82b5448aec7b9066e87f1c123e1edf5ac487cb5db11c7b98400821755b72b3b9057485ba4148e09170b7b85ce469d62658d9dce4ee51b72) (ReplayFast.packedGroup 3 0xc5f065b87c7d24d21f8f264c8319416660c4b1949600177e520bb6fffce3fe5f4920ca15bfc8247c3dbecff9df9485adb1ff30be70673b8fe36ff380810ff1a8fe58ff2251165fc71fe63afe1da70ec38211c2c4efa496b68859841a8dcbf9d9fc8317d55520ce6d9fcf8fe53ed21fd7693c78fe77e521666d1fcc215c13aebf290f0b7f7e6180209490b84a8be42b620871063887f242f0e0b17042b8795c13ae0c37523cb67e414ce09694474767e62caa1d7f0474b5be41a5a172d0f9687d5c16ae1611404085b9415da1f890acd85e6c3f3615eb060d8586c3df60c87043d8221c9ee9d6f9f6c4bcbe42c6e9af96d7caebe43c72b6a8dd7cf2aa4112ddaf9e554ba3a335f30ca10b088284416ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3ee102e3014165a172d04568779c2dae157f0f5fad6e43f7d8c05e614bb2643c1efff9128887925700a0ac90423875b5f651b805d1fcba014123ecff8f402e00142f2e) (ReplayFast.packedGroup 0 0x567c121e08a70b6f82dfdfbf2c2050622a91e5dcf2ec9904eb82bfd1372))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b47 : f 47 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 95, 97, 106, 113, 124, 128, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 95 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h95 : (2 ^ 95 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h95, h97, h106, h113, h124, h128, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 95/2=47 by decide, show 95%2=1 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b47 : CertH5.Sinz.extAssign p w 47 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (46, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 46 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b106
