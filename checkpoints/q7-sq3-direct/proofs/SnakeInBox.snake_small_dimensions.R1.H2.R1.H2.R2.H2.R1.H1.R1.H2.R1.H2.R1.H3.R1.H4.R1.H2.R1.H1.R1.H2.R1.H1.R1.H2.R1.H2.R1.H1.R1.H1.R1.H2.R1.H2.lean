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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 100615985488007) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119309428007061))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325255864341) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573461)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))))) (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 119311039013061)) (.fork (leaf 128107132035269) (.fork (leaf 119310502109321) (leaf 128107668971721)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121510062301381)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028197556239) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 131405666967751) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 122609439694991) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 1761367)))) (.fork (.fork (leaf 65426915254343) (.fork (leaf 48934106488855) (leaf 65426915254295))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))) (.fork (leaf 135804250415303) (.fork (leaf 135804116066455) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 105181121517887267174711324) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 140202699579599) (leaf 140202699514015)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 6778806307) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))) (.fork (.fork (leaf 66528440164409) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))) (.fork (leaf 16846315739) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 141304224768237) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985975) (.fork (leaf 140204578889951) (leaf 140204578889919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4260159) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327))) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (.fork (leaf 4309357) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407767)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4489729) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 12080341044) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xf9c0f0e072f03ed81fdc5c722e60a1448156e5b996de2b643c0ec20ff62da707e6ae5c216b016b405ae03a223af81fd60fd66dad0fdfab391643c0f0c5c946e542397c1d7e076107db83fd80fcc9119477335dc41abcd4f71e6509336e51a12801c6685bead755c752e5021f1ae47572551d540fa6076d21f25aee20f27579e229980ccc0d2f405956c90ee55c8d6a8fa10a8b91687c607db95b243b743a281cfd71da966486422e3a97210b8f88e8a6b77d51f83fb039a81c5c8e3343953547da33408671c775c7947d315be073f571d9af928ecab75956c91ce7075603b095b243a5410050934891b2e1aa11c411d408eb04a781c600e980756075901d840ecc5b992e30039c909755f56155487f604bd9712116ae0b5a05ad81d711d6c88872599229d8170e0496436d21b711b748d9606cf01b401c160e26037d01c499f9d5240b8740ecf6e1f97100b88289ceae0756f70e9d56f7afb1042a0443822181d6cae370e9d0642259935bd1110e0b7e1d6d5bcd2599210a8b8508a1f0288014440a240a26055b82ac80ab4565bb78b07862dea1704d1c9e07c607db81f701f8cdc1942d602d680b5c0fb247d7b6d683a055240aa3056a843a022df8110e1f5ab7fc0ffa07d503fec1d9c0e6e2e0215240a6b2d7c242de0221c110c2faa165d079c82d602d680b5c07f447ef36d683a456fa908d458bc0443822188d1e448f224911190966207966d848303cb7d68b5702d602d681f94db020fc95490657f5be86de78e8aadef22d6c0b5c15d31331239f80e700e2e07459600ebe956f541cfc0738071703a2c8cd2d490044515f49031c12eaa8fc1f801ffec696444383a3d097405aeaa3f0aaa4321029d81fde5b9d2de281e18b74d6f0e144c0e8ab73307da2dde23a29097405ae2a8fa10aab77d6ee10b5c37cc5491d719add8238b90974551f421515c64ae2856f71c775bac073f16eacb71639de09756e7ea92057146b8ca10a8aa3e1d121716073003ee03a2db73204ba02d71546108555be21554846a04bd83faedcc42adebd555fccb7125b556dc922adc1fd55eaa0f0c07da2dc683c9c1e655c561fd4072e03fb03e6e9f0417610fec09ce028916d6109700972055782acc156c26f92dbba2eec1c9e07c607db9522116b75242080085d86daf16db112fc097f071b03a581df609d351c6138dadb536d7039556d8116ae05ac05ad02d6c0ba807c903f223f29b10d619ea90edb5b0f930f0f03f322d6c16f4fce20b420b5fb6a707862b8281f5ab8a49988adc21e5a164e5b02452d02ad81fd56d36aee23cca1f3607da039703fb80f0c07f62d8496cdd12360a66222db6d001fff536617648c9b6d9c3646d18b40c5b079ba1838c4556972cfa56c49b65c5b2f622da1604afe6d7f943070f37ac87d38a83fb014b80a60571442c096c8c1dd60ed76b8ca83d948cead7615548bb2464da25ec110e57f345c38316c0c5c133f47c5212209164c89542af036580de4295e0fec4b32476703ffc0eec842a2a6ca221c5bbe3f4e0c840a67029a12cc9b606858188c92662a71558c22d3412cc908545a7342c081110110e20f6443b81b291b2e8d9a46cb01b301b360daa06eb8376c1b7c06ea09e816ae0b576dae60773038cc0edd6ad212668c9a42e016b6d0b8c0e5f075f83c3c1f6e07fa26538f32820021f68b564880e039a0100112668aaa43fb16ac9088c088e0447838edb2460c0f257a1260813ae89d6426201358b5180aaa43fb0279c1c7ccfc90390211a05bc2d7ea0a190ffa07e3039bad5a43bec1db48faa42e05146ad59216fabefc10010bb08c9a6d4e22ee80c540c5603b203ff91e6c8eea43232303c0d808d8646c3a199819a60cd606658343819eeac36155487f62d3d969dc0ed0289743bb2303c95e8498204eba2759098804d62d442145808b026f12cfda2a2d1fbc2aa90fec09e703b5213181316598a098083b590ed88a2a023402a7c2864100108100ece656eb87594a021e18a26057b90ff107da2d382221ac8ac3fb88924448f03c3169a40f38c4640f2d2ddf1f9706422c86964550b02072e2d30a3fbec8dc3fb80fb407862cf9967f108028aaa45d92326d188c07f6062d0316c0c5c0bbf02f00329819540f37429d028b80c1c04441b150b7482280c42c29b310f7016ce0daa46d5a13c509e0864946cb01b30157e0ac606d9037281bb406f2037f01c101c3406d8037201bb00de20dfb070381c30b44484580b5ea119810a409bb058d213d00c44360213fd0401424d231180ba407f604f3830c8b42604106d02220dc08ac0a5742d024d4048bc100509348c4602e901fd8102e04660429026ec135686220292216a911f489470ba30401420824efd09cc88371bf381439169c2c6aaee21e620fec087f107b221dc0d948d9606d5363c94a05719855522738b3988566056381458145459502ce701dc90ebc59e342de144c00f48d70c1ebd581b43fb010a841ec86ca46cfa36580da00e1f0707816f8b3a259d315ae84278a2b9656a1764ac51193707f603010a9a549ac24cdb390326a12668c9a5b15167110b8c0ebf0773216fa653d6538b2a00fef03fb15c650854087f107b221dc0d948d9746cd2367d1b2c06cc06cd81b401b540dc706eb837a80e100dcb06ed81c281c4e0e0f092684278b2c885bc02c402c58b308d91e03fb0279c0ee4875e289812afd19a40688068b834c80d580d5e06c581e9115548c9b43fb1345c13cc4d2607b9a3d79318d6622135e04d825e50a9f0567a1439151cd87a0fec597504f381dc90ebc5130255fa33480f4887c2668682aa90fec0f5e4c635966855522ec9193687f6022c0b7b1151626e9137882b3d47848bc6427201984197e18065bc2d7ea6bf107f615ae945700ebc2dec161b8a4d4b2b4076c5ba18ed7a55fa33480d100d17035603578b2a4d7131ee7079e5ba60f3b876d216fa8a342aa914e40a6e2c9ca3aa81f4c202c476d23de91ed4d1464697a34c90b780666066915f8d0d620686021504d8d61243fbc0fec075e1b4424d8db26285bc2c97d1d783fb15f8d10fe20f6443b81b291b2c0daa06e38375c5bd807c243d2344fc7b9c2aa90a2c0a2a071f33f24390411604638b79c96eb0aaa42b2025e812ee5719443fb61c87f71643c0fcc0edf43e481e0ac8742d6eb39d5fd2b64c2aa91236097b053b03fb80e5c0bb2464db6340b1a4888705c395fcd18b40c5b076503c681f4c07e0199115fa4b1e886020307163c079bc1005b004858e457321fc855521fd8b1c08daa436b236581b360dbb06db81c4055e02670032523e291eee85666f27486726ef121a01e9e864a47b32387d0e24c86106cb01b401f148dbb06dd2af083c303e6e8d9c24cd193485c6075f83c3c1f6e0ff62bf981f9916b605d651a283cc9110d5bde12de04b804b9025cc15660feab17758baab770f9bb173088796650aaa42ec232690fec586742de1623d0bb80bba0629818a818ac062c039a01d901dd490d5433e233ed0ccc0cd2034801b000cd0064607ff28200170e07e845ad8b7741e6ca72005170b90441362dd22216013c55ba804c4051d0f768200360690c84588644070203c4982072a45add1b8855521fd8b0d28a7605c3961d0afeaa706074b03c680f048eee45ad828b85c82209b1256099103bc41001126685d8537c961ad12fc097f074b0d7a84e9d524116b682f6ace48b5b48cf58632c0d219080e5d60da0bb08c9a42ee02ee818a6062a062b018b00e6807640775243550cf88cfb4333033481a140690069d81b000cd0584907ff32cc919168c0f4e410aaa4321029d8afe607e845ad961014df20b7a77cb0aaa43fb03cd94e400a2e17208c01841360932535d221b8200224cd155485d86c11225f812fe0e96078d01da1128c8a76033e35fcc0ccc0cdf068501a28afe4a6f913a7549045ad83f2d0ee48aaa4443829d81fdf5c661266cb32421516025110e0886224791248128c867c4333034285cb2549045ad81750899c3f4eace48768071981dd90e92076e02ea483e855522ec919368a76044395fcd163c8c5a062dd7e9ab6e0a29ca714a64dae33549045add6dd8443d719855521fd81e3425f3077729c180ef08a2e63ad055226390aaa437d30f711b3c05660388864a855521fd8a2288ac7a2330fb607f795f68966488878431064203b922aa9110e0a76adf905ae2a8c210aab8441fd8af7c57c243a2216b81f6c5518421503fbeab041fd80b5c0fb62a8c35b2408540eebaac107486599216b8085554620c844afc4607810a8956eb3a2080085c0255fb2b7495e84982066902499092489d644eba362c082c0846256588168200a2aa917648a1f0288014440a240a26055702ac80ab45782425f01308130c0987071d03a681dfc078a0777a39d90ef48ef2698c15e301e0c8b5b2b35229cdf50c2aa90b02044404eda159014e655102b62a16b016b4f7aa1d7c0f9b03c301f681cbc0aaa6bb421ca00e600e6a071da38b90e408e3e6bb89123d0a755dc20fed5a3a0fec072a6247a2d6cacc6aab7176f0221a8ced5d850854565b039c0a5006f9856ca0e850aaa659921908aeb8853a0f310bb2464db5d190bc40c5b032b03b281e6e8f4f6ba603f4916b653396b64816f0adb274cead88860e02de14ce50b580b5a63db0401455522ec90fec5716456b815b00eb00fbb0795a1d050f42d71b42c081838a62807d845ad14ce5ad9205bc076f2e20140dc897b037c21be91becd37f46cb036780da00690471301b700e220dd2033304934093084f046930e1fc64bc3eb916b75b2a0fec058128cd511bab7a879885add6e282895711ab850279a69355c3dae1a1caaae0c875a45add3eca68a937b66ff42a189bdad68e96648642adf136741f970b5b05bd5669823881c600e980eb203a723ad90a24d9d20b0207f6075f03fae88dc1fdab7b43afab7ad55baa8c41f3ab79d4ce69acc1fd89664864228cd56ec872f83c3c1f6f54c2adc28b5b2b39a3fa81f3607f603c315b891c9e5499ad510b7a88c107f628a981f980f9207d688b70aaa429d029d8769d5b550ecc0f376b622ca6ab698397ab67c12690fec094f2aa5074e83cc21fd8a3340b7a150d51a585bd5339848d959cc0f9c05be078756ba855522ec919368c5b039b03a3d08884b32429d01838e99c1cb8ad4489ce028903ed8ad5056b043a4a2998460ceb4a0fec534e6589019080e340eeb03a503b9e8ecc1fd81ca40eaf075901f700fc1478a0fec569942b4039481d5e0eb203ee01f80a3903caa0fec568b451314ce50e708471071901d601d940e9b43ad2111096648642a3350fb62b3aa397808008933455521fd8acecd6774238811c811cc0760076501d2587848a5a029d12ba595ba3b3a1d7d4daa1d374a661cac075aa5d10581acd50973055b838cc1dbc0768076d03b981da55242accf598e0fb40786a3c90f0f07db89d20aa383b9a1f36565f03ed01e1a23042dfc0ed0076e076d445baac7a160416b6564b2b20212f81c6e0e97077f01e040f120f1b0777b4ce5110c0b7f1da50a77072583aac0efc0f8f07cf83e9c0f28d339444302dfc76dd567510ec087e04431589cac7087e107fbd61eab17a15a00e50075803c003e381f740ede45bfd2b6ab0f22e2c0e60076003c403e780fb856141dcf088b071901c700e4c0e520398839ac0e348b7fa67355d32b09a11c40e30074c03ab03ac80ec20ecb03a522dfe95a41005082086ca46cd2367d1b2c0d9b0368036a80dcc0dd706f5036f81c4e0e0f09e8157290b7855b202ec23269abf285dc062b0315c0e69569e12668aaa464d21fd8ab828642029d0826c249a55df453d83bec0f8c07aa479f34a9d5c002100460583da90d628666068301a400d7c06305aa304006aed22038101e3552a54f040043fb01e18a39084091d692a05a953c314c1cd40eca078d03e980fc00ff60775a2dfe959c17611934d5ba2355156ecab82862a062b119847ff41fd8891e4492234911a3c0f0d47220ff5125a155487f6029d0826c25028c6b05bd156b91e1e0fb703fd09d22953c3e6c0e5c05d8464d356810bb80c5703b203ba90f648f4e5ab8282a84de23f9a0fec078603af51b283fb03cac1e540eee079b83a6c1c760f32038f03cd80e9c0f33079382dea8f04b5e863a40f2b079503bb81dde0794074d838ec1e64079643c8a1e410e3c074e079983c9c514ea063107b21b291b348d9606cd836a81b7c13d002df14ad10b580b5a0797a9bc479743ed8aac0847103b01559caa908434aaab0aaa44e70219c10d4074943ad229da88dd5559139c0867043503af81fd60aaa47e5b446d14ec1dcaaa9d55221266d54e4238824f80ec007642a8b07499577a19a919ac06b4aa9330063d930feeaa3d55422a9f23b2c0fc207e868cd0f36823881d600eb4d19a1d370fb6075f03e6c1554d536429d1324c1f9d4f8215548f33294ca1e59a2368a7639170933475f81d841f740ff207fb024ec093c111946ada19981996067c1577850d821a2cc931e650feaaa37210005bd52a785bfd2a7839703fb80f0c0f9b03af5514855534f8474dd53600fb454f64787550b8555214e814e60f1f42e00ed28555354150a740a7329aca16fa10c553fca6b2d50105bd879c96742303c3fc42aa914ec07724499ac860128c8cfb43cc233497a6c3978a9d885bc078703ed80f9c0fef07f581fd81d7d478a1fde07ce078703ed81fd654dd44e70b77c59d08602060781fd81f968ebe2a6e07f8875f54db949ad11b83fb14f803cc54f803ce424cd126c07da072f03fbc1e1c0fb603e71530d0b7853594bc0219080ccc06b1171d14d81a37052e845c3952da953552e9a954535745bd82aa9a9788a73963b0b7b2a4e079caa5c08ca29abc19081d7d52d663b052161fd607f62a58952747e5c1604a95889ce1674352ae88b511443cc4180948bc2aa90fb407f6078703af81f6c0e5e07f783fac0f9c549c03cc214ea9f049d017d5cb8e9a1582f0a0d63549407e332cc916fc088a0fad064205bd01f591115466a12de04b804b9025cc09740aaf055b01f6aa43d4fb83eb4126915548c9b69f5a2738a8ca5444453f815041d560e7f49c6a19f119f68cfe68028199819a40cd6079fa35d81acc0d8e028b04d8c292438150c41abf1c1f348f97461983d5908d0b2ae09348aaa464da1720172c07600745a4e350cf88cfb467f340140ccc0cd2066b03d2d1aec0d6606c70145826c614921c0a831495f8e07f143f62309c0f608b5f022c02cf946989bc6a85e8736076501d981dd6938d433e233ed0ccc0cd20685035d80cd00d6609b18e05418a4af58421508d1ca7f92cca0802849a455534fec271a867c467da33f9a00a06660669033581a140d760334035981b1c13630a490e05431068c5257e3830cc184e2f58421508d1c0fec5401422481128112c0e564717a1c851cb68e3f451384af91b548dab46cb01b301bb406ec2a234b325e6d94ff01dbea467a20320bd5f530471071903b180e92873869f992cc9110f122a15548642053b14fb50b020887a22d075a45bd51e4855534f7d08e20e32075581d801d8c0eca074da1d2514e6445188b7138d433e233e919f68cfe43330333c19a40cd606bb01b201acc0d8e03e714f110e64076207f981ff01dce8e8b4799a22189664864228cd14e007e742aa9a700538a533114ed496648736072b239bd0e3c8e2f4894828b85f8e138a73090401424d22aa90c840a7629d214e7111d408eb076381d391ce48eb6424b21838145c0b8756110736079ba3f490c1c0b871326ac8bd8012e0561cbc538f45938e05580120602222da2e1ca720879a43a330d343f9530fe88dc1fd8a7188b8788c52fa968cd445b855521c680e940eeb03ba03b4d1dbea8972603214ea59942dea8dc43eb94986060e1c4029aa10df086fa46fb236581b3c06d0071301b700e220dd20926824c90c98934644770317951bc3ed81fd60fef03fb51c8870fa1c411b2c0d9b0365036ee1e5546e00e3c0f37079581e680e9c0f33a3b5535762f40faba9a7346e0a6a48e5669a3d33ba59934d1c1d6c0faea5533858073783ffc1d9e07fe07fd83f1e8f042228a67a533e68dd03ffc1d9e07fe07fd83f1e8e443b7a953439bda3741c6a9664c5e81cdf040145d92287c0a200511028902898155c0ab202ad14c5d0984098604c3838e81d340eff03c5039d90ef48eef477934c60a63c9deb444314b0876942aa913bc89db4301014e8a2c43c7e75262aaaa53652c107db531282d88aa4058d4126915548c9b472f14bc514fc0541075701f440fa80794473fa3b6d1e7e8f56696101f29a5fe853aa5fd52fd23d10fab8200a19080c1c1cca577408221119606e646cb01b280820899b24c14b32432114a65a54cd2c2297422aa9a54c853aa5cf0eb6a553060e07f783fac1d7c0bb2464db324d0c220c2603a321e990f6295010d0181f1127a04463696883f690b6212c0621631e18200252151ab68d5e4333033481996068e0693019e841f08826040b2eb698f0028be5aef4a9e085452a2295b14ad10e3c8e2f438d211105da48e56462552a78795b477cb04d4a65a54caed2462514a9c2bbe52a9422203a2c0e8c0e8fa3c50fcf07e9524b82c0bf57877581d280ee80ee7a3910794473fa3b6d08882ed243e523129fabc246ca3bf4a561e6e079a03a703cce8f0410051554a6622945a10380e6c0e56438f238bd12f6e6121554d246293aa29d8a4f0527d2940149351e6e8fd2430751ec87dd83cada4f23eba0934894f03a723ad90c1d48921d5c07c803ea5273a599345887d5c100509348aaa45d92326d188c0642053b1493514fc054103e8819500f948794473fa3cfd1eac8b870307025ec62b020884e652bba08324093243732373911960d960366077990d94070c05df010410c304e86a4940fcf07e751e287f594891a3c4860e0f350602292183fae9124100509348aaa464da29f80a820eae03e401f440fa807ca43ca239fd1e7e8f564539825ec832420884373236588bba06ca07d5a7329170e08cb0499210411064041a3bc50401455522ec996648642053b147b0a3f48ad702b603ef80bc20f2b43a0a3eb9498620eb458da25ec16ce0a4a037c21be91bec8d9606cf01b401c3c0e26036e01c441ba4124d024c213c1192e847e026b031ac0c828a52465b48638200a12691554d1ed4475023ac1d8e074e473923ad912f60b871803049683fb51e285d92326d0bc40c5b03b303cdd1fa48b873a67058103043f57a8e401f68a3ba858113c13f57a4b8947690c84e162a398d1d107e5a2aa9a2368a5a0539029d814dd454a085407985674218100c0c8fee9660879c4215141d567442738a36451b7259821f68a37045e8224c30f090888088a052d0a9f990861dda0a684081644f058188c10aaa429d146cd0b032eae0fb5116e15548a1f028801444144c055a28b6219080a74519728cd14688a31c07a247ad3467c3a141d010f408f57555b8bb785b463dbd28ccd15b82c0cc93824d2f82c555410a8a320a77c43a02bb4908880c4a890d518d42c089e09f9c4574d52800aaa43d123d690e84a6f2555b8bb780d948d9746cd21b391b3e8d9603660366c1b3c06d003730375c1bd40de607138377c1c1e124d104d8b800146444631183b45787bfd2cc10854516428b281d21110c04448d135161a2c546a642220740a420c8428607031285da4574e08fc0a9f47f1201c25030c4602e90237d11b49a040455816c93bc0f61699261e0a0ee48933464d34518a27285c6072f83afc1f6e07fa07992144a653c39281d5407c603e903c9d0a244fa8405906b146b32199819a40d2f06c5b72783ed01e610a240fee03af01cb8962485ac1b182181026c686b143592359d0d68866606678334c19ac0cf3069d0354c0d50066a255f02bdc16cc14401a8a10f4c49343fa8a22c1e6287b82dd215592c25828903fb89fa2507003c3143f912e604ba07cd8e1c80e5c07da288321d78271aaf53702b510157d4a3a790e70b1581d6f076a4739ac4843b8542601f36075e039701f68a0c650a851930919ca15450ac03b93409ca1de8602a1dd50e71674250d9199686684333033481a5ec77e080084014499a181026c69afb0358a1ac91acc86b447eb21998199e0cd2066b0339c1a5e0d56035d033ec0cd4046c446ba11300f488fdf51e582d78128ccf8f444d01be11be48df3437d237d9102c8d9603660366c1b3c06d0041d011700d940dbb06e9838980dc406e40376038a81bd606dc020823d794182124d096b4fa1a58fb2ca09b1c6fd86444df360ee48b87284ca4d8d0d62866606ad942781facafb70e890b27101001d110f48ac5c1fbf37840e890a660297014c09fbe4ff827f69423d1db4d0711ed5507b4301042791c168e0e4707a36581b3606d0036d036f81b3e4fdc283f341dd0b782ca40ee50e7b4739ac72439f541d0a0ee4e0a683ab784a83a92c7d8fa499489b1c16f00ee4d0271ee70b87a04f078628019418912e65066472503aa80f8c202c49b5af3c83af01cb80fb43579644f0f9b03ed14014a0185047282ca1d2549765027a05750501233941511c66d0270e45138d27f8851aca058b07e150c098a28258919ca08a1dca0800893342230223c4f7c1a29a014345a1554d01e28172180826c686b146b32359d0ccc0cd20669834bc1b160d1f1b93814606a18a25c44770317840fa0932456726818a358b049286d08c60800893342390239dc3cc9b9156ba109e4705a38391b2c0d9b036d036f9373410011266896f055984e3508e408e71a8601d494d74ab5d084f2382d1c1c8d9606cd81b681b7d3f520d20869143330333c0d6206c406bb93dc867dabd489c542ad814cc052e029813f7c9fda4ff827fa23de91db4b1c91ed524c10719a391d56d01c8a9fd2846a1bc2218080ee48b8713720f7383a4a1d491d4ea4bb56d14fe4430104d8d09d013fa9c15146b1674250d81ce68b878463076e43db2c7243df411a827a04fcc27ea0de110edc87b645c3caf783a4a1d4949772bde16ae05ac05ad016b80e5d3eaa49820e33657b8722864d33f050d648d664667833481a340d8b98390c9a49b193ed115560a9b27db230a80ca2a30a46c524a2a57dc27cd235f349e0bb0c9d702ef32be50d148d1643330333c0d880d779a5b4d7707cdcfa28697a34c90ccc0cd2035884d8e55fd3c467c642aa9144e4f9c455d0daf1801c100509348aaa464da2b3d151e05480a41212a141700caf440b8234db67c2c790b1c857288354f6a03a222aa91fac8f5e47efa1e9114542ab221ee011a008b02be616e8011b96c542c4906d5236ad1b5c8d960366036781b640dc6037f01c101c4c0e2b0372037ec1c5406f60926cf2a828081d111fbe8fd643d22126915548c9b428b0116055642dd221ee0b7206c5411405624813d01b548dab46d7236580d980d9e06d9037181bce06fe0382038981c5606e40376037ec0dec124d279ca2ae8151e05480545812a1195eb6af446782e7c12dc848a1b6723388200a126915548c9b4567ac00d6f44b65f44a38de7009a205544208219840cc52c3e15548c9b678f22ae8154c0a9f1bd1232bd6d5e8b9b0633830bc32d4126915548c9b4567a2a3c0a900a8b0254232bd6d5e8b9f0310031ec663427a89c104e622745a29980ebc040045552176117648c9b43a233b8112fc097f02600202c1e0e8f0a4779a11a014542ab221ee13bd50a944e85276e9140a7728b96513a68c4b26bda19980ce2067c03400231c9dce055c427c248b434c424cd0a893b0e0d0c8cd20699015710a893b221fac8fdf43ed4ec2a58e2ddd91b548dab46d721880187e0d96036603678178c8e260828237ec0dec05720657a11581634c9a305a7059e8499a339819f6068204638668c4a353ad89d7413631ac6015711a648cd202df4abf8358a19981a5e4d950ab9093342a502aac9d3c8c4b09b1a1ac51acc86b443330334819ac0cdf067981a280d10066a04f30510009f089f344c58229d12a64f6215548f5e4515011a0556443dc2742816f86eeccabf466901a201a2e06ac06af01af013cc4e7126930f7383a222aa99ceacdb803b8b39c83d742aa9176493d044bb836ed0dbc8dbf46cb01b301b3c0daa06ed8375808dc89e71b35931c855521dc11eb68a2a28410bb2643432c711b548dab4619830fc1b2c06cc062722f1920a087090613815ca6e4c25bc12e40973055782acc156c4e56272aa3c1d0e748f0a66520768a6e10738820023269271a867c467d233ed0cfc8cfe43330333c19a40cd3066b0337c1a14068a034801b200cd00d1e03448363813cc0651671b2262840ee89ef46258229d0808d6be9c14ce31671781dc15a201ee20ee2ad101ee50aaa665203b5d1dacc8684515011a01b5486d646d72d8a86a4a0d9606cd8367813ce0dda070f038980e2006f6092682aa917648c9b465b032bd18ce0a8e0324a2b3d18d60a9f065da190518660bff14370e7356880e7ba6c99371c0e88cde044b9829980fb44dee03af0d6300bb0855c495e234bd0d308d324699a13600ccc0ccf06690334c0d620d160343035ea59542aac15360c9a4328a1b111b1686660669034280d140d7606b30df489bb7349e1faccdb81fbf0aaa42b302b388a0432690aac0a9a054d81945461486c446c5213600ccc0ccf0685019c81a3409d344eb213d869ed2bee0c6809a70be306040303136840e88cdbf475d23add99481d261faccdb949c6a33ed19a40d66463d4db7665207728555217611f64077142ef22e1c4dc8097b0358a359d670c0f7243330334c126485300543026286af60690068f823b8c9cc25cc14cc07da02ec217790d628d664333033481a5e0d8b268b215100b7cd49e080085d844bf025fc0980080b0783a1ce91e14cd55265201da114cc2aab572ca312c0c484d7b4333019c40d180a0b428322a684634337c0d1404f842a22ddb820022aa90bb08602084f2382d1c1c8e0f46cb0366c0da00daa036d036f81b3e4d4f44bf025fc09800efb0783a1ce91e14aab249e8028a81de6cd5504e9aaaac0a5c076843be22e1d578432691a148666034601b108bb8194612668aaa464d3342c0fb44d2e429e029e80a7c0eaa049d03e591cfc87cc476d2aac9966609730533028a81e7ca02c495e21ea91a5e8d32426c0199819a4125b466581a1813167b720ebd34aa0bb08c9a64ebb7c283b9225cc14cd34866f94313a150c098a103ba27bd48602eae0e8893d02599816f8957e8cd206990362c0f48cd13668a934502ae41511aa5c90cc64d534400fd4c8681eb70aaa5a84a28a87af4d5390a88d52612360b87106092bdc093089325578011f811dc2319267523abc0f8c074047d921ed90f7ccb33243401e811eae8a8604c502a58135c09d3468521a190ccc0cd2033e034c8271a15720e8884004499a2aa996660f9b0846a28a899b088e71c38a3a9d0ea08752454302a58135c43c36a194cb92666a199899a0079e479d22a58135c591e998687c25abd8f5e8685034bc1ade0d762660b330d150c055c43e122a587af41ed16f7c3d4a1e76879e479d226b813a6898f09ca8185862742abc271a867c467da19f90ccc0cd20669834280d1406900334034780d124ca9664a07a483da2d7947a952cb91756935326c70401455522e1c12f64b15658a2b0b0670c3823445781be1093088f6046da365810968246150cd6be155489ce029d018381fd64c3f459383fa80800893345552326998a64c79450f828b80a284c2d44470223c09400734071721c8109744c2070514c554235016c488582ee021fc013c109ac4c6c07cd930b10a2005111e7504004499a2038101e088e0447811200e684c4b471f21c810a220c3b028321a311a348d1b43330333c19ac0d76035901a98cd5c1cb8975f30b616ae05ac02d71310898964c48450f8144620042aa91c5cc5cd1cb50f9b262232d2d8b9a2aaa1e140fb288a30aaa4747317347f342aa9981e8a1f0517028ac0a284c1b261aa2d680b5c3a1a985c84ba074701ce80e800e2e073f43c2a61583e6c1fdd302208008933464d21118111c088f025001cd01c5c8720446b2339d0ccc068c036206688328c24cd193485c605c783f5d1d148f4a45ad012e8185604500b059119a5dba2d5c98060fee039703fa81f3607da03c343c2871983b981db52cd60a200511051302adc0ab438da03a224f401fdc0fea07cd81cb80f0c4bea12338ac200ee48401424c2497c09e0c25d042783ce909bc5772979a07da03d2210010b7c075e07af2521541108d5b46af21b993ade866606690365818d60ccb06a7035480cf406ca06d302d98448485b6424082bac8e6c205a080085bc058781e910fb4075e07af2521541108d5b46af21b990ccc0cd206cb0332c1a9c0d52033d01b281b4c0b668e770f9b25bb83fa897020fee25c612e28975c8a260e894ba325c732ea80fb50f0a080089334447011201c5cb82851e3a0e98200217611934840a071b03a580bb40bb707852a9ad1ab68d5e46afa199819a40cd30362035b81af406514304ac7187d90396a1e1416b016b41faa969e851002888e3680f488f5e56d18822123672cce12de0973025d02adc96924b7947752508074752cd528412d2e0b420fea96e908cf58970fee25af216f0969e851002888289871b4074449e80b9ac1eae0720077983d6d0ea00f3a45ad0b68c11be88b60233197ea5a9b2d3d0a2005111c6d04f405cd623f6079d32d1980c6e00a969e851002888289a5a741cba59bc39e99676c20e70050740039d44519260838b9283a38ce0a20051105130e368967693d0173583ce95b46121c082ccb33839e239e980c643bb163d078603ed445183b701da2228c4f41a76c3fae598511907e7521141fd52cae12e64abf49a68bab87cdcb299be905dea58887f88358a35990d68866606690335819ce0cfb033523d296742c850a1b416f83bb42aa9145404681a83ad8a81b5489e7596532ce02c72421a20d4d5dd903c3fb80fb52c3a08ccb1c2080085d8657e225f812fe0eee42890303c14ce38164685234390ccc0cd306c302dec191c8c6e290f072e95eb0c37026c05068263030a84f942aa90a7099c20ebd2ba20bb086bc466901a180d8409d744eb2323d191c8bd302fc229684b98491a43012af50b80053424b88e16189f60b5a25561273995a81e6219e6867a467ba199819a40cd6035881b100d792b020800cabf466901af01b164ac5256592af82880a4821996866a4333033580d8006b488950cf3467ba199819ac06b106c3c44a83342d4d842d13d385bd9210492e6cab624328e1610b5c1d1208d40ebe24d22160495608a670f310aaa655612aad12f61dca181e1e6292e2385845ab816b01fbe87f6227d915a89492079864e481dc90b840fb607f783f5908008933424d22aa9939c893604a9129600f488458028b1219d6bc82c491b150aac85ba40daa436b212a11b2c0d9b0467836981b8c0dda0713036dc94d207c264d2832390d808d8643330334c0ce20d0f0346035381aa406b106871274816cc0f5e42a90d99c933ec96113ad0401455521540121c29e9624021259173e05480617827f90a0084f4420d0104128f004e110a709ea02a2128640ab88f5e42a502a6c90c207c265131291c11b6844c24f0a13189edc1a299266345a0802849a45d92326d1b548dab436b236580d980d9b0365036ec1b8c0e0b071301b601b6e04a8448711201092c8652246301041935a14781783223ed191e89c7028d02f19178ee676093488cf0233127500950ac4b46dda104415cc48c606cb126601b5440f209348aaa451504af908d043dc1b150aac81b548dab46d72279c1b2c06cc06cf036ec1b8c0dca06ed01bb80de40e1e071301b480dec49f524e73269412a40c8e5aefa12a109ac055224cfa20e9afcc100515548bb2464da2a7c20a0850c42872205c08ac0ae6027101880259e0bc64657acad093460b1a45a713bf918521360186e0638064721b01933e8666057b035ac5f9c1360186e13436f4d08cf0233131ca43082a58135c04f26bb10bab5aa4a33487ea686c25dbb0aaa456381dc908008aaa429b024ac12540fb607eb2b74820788daa46d5a36580d9806d224d321b011b0c866606698332c1a1c49ad42088115815cccb4608028410441d0119815f6499f426b2f068647231cc3e1511907e5c2aa919368cb3032c0acf820021b011b0c866606698332c1a1c4b1617648dbb436f236f91b2c06cc06cd81b441b8e0dcb06f3037781c1c041c42620caf892f889a705e3217c825e4a1c94685234390ccc0cd3035881b1223342ec91934934a451902ef813940a5646358bd2c647525c070b085120f310b5702d602d6c0b5c079842890303c14ce44fb22b5116b00fec0ebe07db125803a242429c0bc3f5915548bb2649aa2b2c12f6097a04bb84f411dbe8eeb03b8aa9fc1b7686de55590b7481b2c06cc0e09a36a81bf40dfe249f88e8d0ae40ae605e32b12d0bf4046605a9a2cd82374100517648afa057d84a550820931c05eb84e99169e11ba1f968b67925b0666066781ac40d880d770360c44a87f783f590e888fb603b92100115548fdf647fa2b1c0ac00536029c0b748207887c247b9a36a918e60d96064721bf80e0806c043330332c1a9c0d52036202d986e4e07a46483a104465ca88164575824282dc4100591588410449382bec090c46d96456ac91864d323b82078c8b2036b21f091b360c7306db83239093086c0423f019981a9c06c405b33ad48200a24cd155485610515014581ebc87a4643081f0991a648ac59eda122012a4041044a321b291b348a9a06cb0366c0ab886e106df02a185b9e3dce09348ae6022b122f9121c48c61c11a24c90db48d9606dd8382c700012a2193488ee023e03dcd13140a8602ae2a935219c12699116c895424c223d81b2c0db746dd8366c095086d6046788db91632233c08cc131c17ea22ef8599b80b8200a2aa91764c890020822bec08cc489546cb036981c16489a45638d53187b8447c02c622f685e3412610db88d9e037d121c42c742aa91b5406da081e22b1c24c42aa90d94add246cb02b1c968c100515548bb2449721b691b6c8db7436e236580d980d9b06cf01b281c1606d2036b01be820789c134563921c515f40afb05e32104108accad208028bb242c622f6815cc0bc64208217f008cc4c6667ee2aaa155485166bd3051205130e77864d27150693cd5edbdf425bc12e604ba055b84e35907c867c467da33f90b7805d403330334819ac2f4606bb035981b1c1c1722f504e045f8e188346198f3441d7c2fa9843109ce075f483b82d72ef59deab1f085ad1177477aa9202156c0ab722d6138da3302287c0a200511051302adc155c055a23d5a2d5c0b580b5a05ad91f0c0e8887a447e5a2aa917648c9b63f39200c1ecc0f5b43d731e588896b7e4022c10f705c822dd209602d8a815940abb02b0029cc38268daa46d5a1b5909e80d9603660366c1c4c0e2b037601c0813f489fe570fa1338185e32ae178d47e0055523fbc8e1e47962225adf9065d80abb07efa2ec90ba40468095f236a90dac8d9606cd81b281c160dcf038111f4d171408ab085ba163915ce88c617648c9b4308018440c240fda49e707f287f782aa98f2c32ec2225adf90157647d742340fdf846fa36a91b2c0e0b8f99040145d921041634e89bb061f882704ef42ec91fac8fdf42be02c6915cc057218d3a30fc5e34100517648c9b456b82b680e8287a143d623ecd0fb08fae4234011608a12846e46d5236ad1b2c06cc06dd837ec27a0059e46593dcfa33391e850ad0072803ac01e001f1c0fba07e3a2dee34551b518f2885be23cdab04d8f348e9216f63d9e8430c7970a31470f85bd8fff855521591c9842aa98dd00f1e07e303ea81d9c0ffa073701ff81ffe074843d423d9d8e1e077663aaa29bc14d607bc63be8f8ba3b902eb95cce8c1e4dda84820a42a356d1abc866606690332c0cf80680033d475d8200224cd175c8d5b4357235790ccc0ccf06690332c0cf80680067f819e88eba88fe024701078128cc4144228b8918200224cd09228826023c02059128c883b12cf38da1c9802eb91ab68d5e43330334819960d4e06a9019e816cc474356a531c901374049257338f8b8200282210dcc8d960365036980de4472c239b0205927a6883f02408b6e8200210050822041044dd8232c10a6847e1734a2098248c2aa915d60b6e42db211f809040c6b171b0f8b82002100522aaad4a4705a383d137609da06cb01b40206006d106cf8c8950820858a0208822ac102c841c420f447d8555229cc12f646dd5c6d11c0922aaad4a458b8383d13b406d008183a0f9259882210dcc8dce46cb01b300d940da606ed01b48644a8589058791bcd1336449a0802841044dd8232c10a691e3446d2747c23188486050b1d1283ed11b811e1e111946ada19980d62112977ab072e03af03e6e345c474422d6208848bf1f81824d2116025808daa51388dab85553123c892444962351a29cc14de0a6b235311a3c8d5446896334b1afc1dbe878207e901e891edec40e13a1bb3d8200217611934c4644607025f812fe04c103b421df1890606514362236291b1c86660667833580d200d27067f2ef3a354112047e9c2df80b803b7e1f8c87d645bf4692a24811a488d3a87d007d311a1634851a640ffc0fff2342c689a34a91a4d1e3444641fa50f1622320fcfa33dc69083eb2b5f1ab951a311df60faa623207c9a344a1e184e86ef561e3c0fd343bb2b5ddfabc2aa98cf60f1e07e303f4d0e9087a847b3afd5d12f719aa080085d86339a2b4815a607d656be09f38583c2aa98cd2897b233721e1a23241e081eb487a25deaa180970f41ce888c81d0a0bb08c9a4315031581ffc8b7b17100646a277216041fdc07f847f5119108c9c465003970100115548f9b2321210241d94464c88a30e36074b4642839401d623214296814e60a6f03a4a1d4912e605c022073ad2873303b181f3645e944b7812e012e40973025d02abc15660ab609c6a19f119f48cfb467f21998199e0cd2066b0337c0d140d760339034680d900d6606c71188516b405d403ed01fd88c2116b28c0c461c43ed01fd88c20bd1a1554c61242b401f780fc00fb243b721d011f5e85b08b9f07f6223d22aa90f000f1a03b421ce94be607784783a29cc145ce24e08008aaa42ec22c9c8bde07da22f5225fc09800780078b03c6810160768439d297cc1e1487784463029cc145c0a0a1d040ef3864d287213f008c47108086518894b20ba2edc5e6a2ef90259fc241e188bc207da204b02dedfc241f6816f6248043ed08fe4894c30e9775c2d5c0b580b5a02d701f680fec45cc055523ed88ba08a730ee50fef88812aaa0539828ba212c17000a6807860499b11bc89f6456a22d6116f1126c44fc62c2b16896a9286660637bf6d8499a25198b6cc5a242a6115ac2ae432698b44865143622362d0ccc0cd203600359818e6b8ee0cf88cfb467f2199819a40cd606bb01b001acc0d8e8895093362c1a301818141129518521ac50d648d6646b3a1998199e0cd20669833cc1a740d53067d81aa016cc458504a3224cd19348bab42560a0f50ab8b8295b0b0933449b35278499b159c0ab8c572449b02ead6a92b5275fd0233480ccc0d5746b301b080d880ccf06bbc44aa2b7219981aac3fa017570933433e0251909582eae1a5e8d32627c0d338200224cd0bb08c9a4555913fc8a7c8cba032e02a6c1756ad06436021b050d848d8743330333c19a40cd6068781a701a9c0d52068b01ae00d783549467b8279816cc0c4e541ea12a80922841e0437ae25c0b6c861645d9b8298499a32690ca286c446c52362d1b1c866606678334819ac0cf3068301a281a5e0d76069710f5919fc0a9e462f0251912a44522462f811e088463acd549b05d862788e675179c0bd30627310e43bd20fb605d92326d8880862e0747a1fb91fce8f7747c523d3d4de0b5e422160b7480de0a1d2886f040145d922b5c15b4074143ec21e8508b033ec4a190b3b8499a24d80a9c3f5317570d5b46af2357d0ccc0cd2066981ac40d8806c206bd444a8555229bc14d61ed21fdc448f2249112581f3644e6078f03f1a22dc1761892044cf43010b5f0181c0c06060501e081f9e0fd207d7113380bbc86b14359235990ccc0ccf0669034bc0d900d8b896b44c21f970ab609c6a19f119f68cfe43330334819ac0d760360035981b1d12de16b6078602002176188c88ad2056981010080c2ed65a8827ce83c101f5a2254994915548b5702d602d686f98862407e521f91145c2e4115770b748893e20d912560a9545ba80f5a43d123dfd6a103dbe15548c9a453583dfd0ca28c6f02a60cbb87e9a2d6e242c3c3c1f6e07e662320ffa82002102224542ded5f8c1001101c080f039531190737410010812075a62320ece9ab907d687e3111807e9c153018de4b0e16fe1dda19368caf5adaa2088477049185d9217f2232c19f119f68cfe43330334819ac0d760360035981b1c0b7b88950cdb4337233790ccc0cd2066981ac40d8806bc06c3444a85fb885385adbf70852f26ed82de0e1c97eaea10046b32334819f6fd7688b00fcb45adbf6f87e5a2d6c42008d664669033ec16f4fd760b0243c245ab816b016b405ae888137e487ff05d8464d2b8ed22520c8f4328a18d8196e05de45e70c4ea219245555a980e0e46cd836f8886a1d120ab88a0609f104015fca0aaa8555228b827a0df92155487444517011101facc4251fbf06e646e7a36581b3606ca06dd81b5a0504100587da2eca080086c446c5aa9350ccc0cd20264833cc0cd05c8a17648afa057d82f19880813411c170400440b2332d0ccc0cdb0679a0fb8679a33dd0ccc0cd6035881b101b0e11291682aec846474100517648ae602b9121883a2210051764844421fcb0f2487da3d1a87de3d1e497293d046dda36f91b2c0d9b0373036681c1c8366344c1a2133372e4116e90abb887cc84f04573015c8943410051764ae4116e90abb809e2c3dc058d22be815f6578e15548df3553fa366c12f406d6692d0d660361044a5682c100112668d66435a2334819ac0cfb03350d62040b41b59a84c6898344218565c98011c1119e6682235a293a7f7a4024214822c9c85f285bc21daac3785d92822136d286e6437422f7d7a8c2aa91236088a119421908851e26d503af1041186dc8c2b030a01e91145640631803024c9093088ee212ea1b991b9c8dcf43742474461221d6f46cb01b301b360d9e03a221f090d940e0b070f038981bdc0deb03888296c249a2b3c462f10e101fbeaa74591327280e60c100515548bb2464d2326d86a28bbe05ef8190516368cb6065f82bec0ca28acf420821b110a8404110333034180d20a5a215548bb2506403f7d869a074461a781e91145640631803024c90930c25d43732373961221d6f46cb01b301c160e1e06f710d45177c0bc70320a32d82f28b4960802c32e17650a8621a642fa99140aaa82ec21140865ec3406195b0c702c7406ae4f012333c17960d47165f05d847af3068483240932424c223b808fc43140f0122f9c0be829d546bb219981a9c0d524569135c0bad0bc6457d0cb7858dc17611934c31c0f0122f2c861e8666035001b100b2206514597a30e81a8e91ae189f0c9a54eaa35d90ccc06c406c7819451536990a0bb08bca02f3028fd5b4e13ea08008c9a466d8339c1a8c0d7614b38313d187405d64328a58e85e1c15c446c52e16c442488bb0667810e10d0272727f3e9076640c875e216683269175c8d5b46afa1ac10ccc0cd3066b019f00d00069c06a7035480d6206c406bd01a6816cc11290328ae1c8859e0772420023269111407f8536a904111ebcc1a120c90126108fc429545b722dbd0844065c6ea32f2b461d2e53820022eb91ab686ae46af30a950ccc0ccf0669010080cf8069c06a7035480d6206c406c7833fc1a8e067a05b301001126685d8464d30a550ca288ff04a32173008a208ef04ad21560155609265321010500bbc85e416650400464d2356d0ccc0ccb06a7035480d88081645b30194509020b6e5121220fc196ebb4a0bb0a49405b72177981062bde0ebd0a364daa4220155541ec1913908e50b422fc11911108e90b78428242150fe9195fd095084ac0772585d88ca11facadd81803012611264c276603187a48200a2ec90f4885d645cb909750dcc8dce4eb7a36580d980df7036c037ec164c2fe6213002c6d167e842805ff030b8b4742b9811f68952594104014278a13c1133604ce042787884208477a55ff8575a0800893349c5108c567fca41d46bb235dd1af686660667833581a1e06b1068b019d88478889b041382359117c045e04f3095d44a345181294c672665e4c7c28456c2170ae6908c55e3ab894466daaff0337412691554b86459f6a251c12a4e17263e085bc03b922228155487a447eb23f7d14560b5e2031c21d96d2a89480accd48e163c858e42b902be815f65a3a16f61dda483ab20909c505070085442076107a16f05d74cfd83b941be11bec8d96036801b281c160dd241b3387203b923f591fbe87f8608229b904daa41ad03e128289152c07724499b06841fac8fdf43fc304114dc826d50543106b40ab887c2454b907184a35027d1236088a20b4b05bc7fec419560d203f591fbe87f8608229b904daa0a8620d681f090800893360da10718336e86660665819f00d000d0f04a322798152e385a1051220590d30889b02648333c1a2c27be12668c9a449b02278837486660673834bc608ea0a2433921530e2a419c4290eb04742a6033ad24a0828a152c20a24697a19981b1e1487463b145a85552c244447c2bec024c249340910419842af3f6aa05a1064d833a410447af2296c71301f0a117c40d8444f02359478e66fa5a4604f044dfad4483a2305ac7eb5062e0b8c1b690db88d9606cf01b281c1606e841b305d8608222a1883001e0245f3102b90ccc06be206c218c16cac17610bc805e6206c21510113c04fa4345234590ccc0ccf034c035dc4080abbe189f2a7460b587448894a359919a40d8b70ef0aaa45174168a04b416784bdb50e824d22aa91764c0da60810ffd882088fd647efa1fe10f488b5e136a828ac344238235803023b80930847e20a1225480950848620a3a2ef815f41e2102c72d3d41beca0646439168e490e015c809e2a065163d0933609f025195e1419f2126685d86091817591ab686ae46afa1998199e0cd3033e0341c1a4c067006758c0d9639808b704b303d794110b0910eb7a1f0918d640a145f509b782ec232697ea6854e0cdba66d41734c0aa179c819980d589e0247af21a001a0e068e0693033480bc805e605e50822112ce86920627ac244116e40ac465b81f09136e557a1ee6a6e40ff140b54499b02d0175c85bc206d211a881b0c0d904ab903b10ccc0ce70d7922359187608b60aeb0e3681fac87a44e058f5e835001b101b1e14874cdf21640294408b6045f0d4912bac38da02da032ed0a982ca55652070f07ef477a587cd035c336b015a126685d8425502a1c12ae40c5433301a380d4006c402c8052882b0a85e605e51012d815891da1aef040042ec2336c19ce06900d792235908d88be6045d05289087088270f012362d1794c35a0bac85d846ada82c90ccc0c4702f201a800b205616147cb031147f05d8464d22f9835e4866603620363c0ca2854e4c850a5b14a513d06a1340944215011105152c097204c216f1781ca5103fc41702041444a516f6994a80bc85bc1a899023c4e86b41e8104403c02ec301fd290a8d5b433301a800d4805901249078090bc882ca0a680c0a06032d84855523f590e888fdf6038028b85ba42aee1720883645bae2a5507af2a324474a1f0a15548fd643a223f7d145c05b112560abb85c822dd203d22b75c150c3dce0df08df646cb01b400d94c87a80b091294358a19981ab629650ee507f86026403b8499b010c0bac99b75fa9a19980c38067c0a75211784a3500f43b9417610d4006a402c8092483c0485e40a6e0c4f8499a356d0ccc067c04a321178a73416f863b02eba806c8fd643a224f410b62b0ce1554c0314517039cd0b7cbc1e0e88877247eb216c449723203161603d791fbe88df461d85215116c543e1266896f025c025c812e604ba055782acc156c15cd1ffaa1d78128c867c467d233ed19fc866606678334819ac0d760364035981b1c112920038772864d2fff9084cffed7fec0aaa43a2228b85e943fff10d40fdf864d2311c2f5aa6420ca33ff607eb22aa90e888a2e6a1d0b870ff1075e0499a2519702a1883433e233e919fc938a061981998199e0cd60ef4835d81a4e0d8e0a490b2a471b43fc057b8092a44cb4b515132f0c0181d0e873c473d23a1909308b5e1044211f80dcc8dcf46e92c2441b2c0d9b036801cf91b640dda0713038ac1bd60df609268c04c0b1c8afb12350e7343b82e24c3b5418080c1c115556a60382d1c1c8e0f46cb0366c0da006da06df0367c7f183f8f5fd3a25cc097407490739ae05455581dc27f4ab8760e930b7b7f0b3217558da199853b0acd644e424ce08008b2710448422118560450194fa35d9082806660358946084cd02a2c13b689ba04df313083bb23b3812e6c89e418207f85fbca16f0162e075e1fc00920063e0a618436221999c24c2aa90974381509c6a1d115e8c0a2e6fc92af0119401f090ebc0a5f06398ceed191cb824271b0b7e7edd0b7a7eaf0c0e7eaf0cd2035881b0971dc2d787ec68afa063f026fc0b1c9340419d0401497b8b51108208dbb457313418499ad54909700972039701d784a34fce10ab40ab603973f4f864d22e690ca2a25e1aad075e0499a32697e7e3f4045c7044655b368d5b46afa199819a60d5206bd0b41031443e6de73cfcf1185416bf18a516bf0cb303fa81f36c7c278b00fea07cd82aa90bb0bceb450f814400a220512051302adc7b2c8bb305e38fc4d1c960e4e075583ab81dfe07c803e881f501f568e7f479fa1e511eac853a1ab88fa947d700edb47cba3e6912f6f40a0f30be8a448d8f4e47d420b671f80839c81c5e07410745838b80e8c0e8f039c0fa947d703da962070aaa4443025ec7df03ee7423881c607d4a3eb86337040145d922b5c15b4072803ac01e850f58bea51f5c01f611f66bdcf45af8d41d08b00c2f62a904004499afa2c7db0888b022401cc01ccc0e6a073721c811c7ca1f71ebe0f6f472d42aa9176485d21f528fae07bd03df61f538fab01ffe0fde47b3a1ea1771a87f445af845015c3c84de02fd02fdc08d00daa490a23658133606fe03820c69d0b548aa602a905d182002827d0aec3d985f332356d15bc066608eca1a800d48083b227f3d051f5383fbc7b843dc41e8d0bb25e830c9b856d818507ccc3e9432cb0401455522ec90984098604c3838e81d34078a0779239d90ef4888675290d5b43572658d0ccc0ccf02e601a801a8e0591165d0e327aa73e7d1f400fa0c6ae20ede0739a1d29f3d41c600e503e7a1c5d047103ac0f9e839c438dc1d2e35711da50aaa5f22a2b6c0c283e6203ba03b9c0eec8eeb076b21da90e34053a176f0aadc7ccc07715edea10a84f9c161a413e857606af24774583c100112668aaa5f178f8787c92888b0223011200e600e66073721c811c7c8e5a4597a14e85dbc2ab702340351d7b248ccf021501a782c3424cd6ae289370cb1996585552f8fd0a740e6e07670d5c43bb4f8717c3c3e2f1e808d5c51c640760076303b390ea08e9e475ba3ae95dbc26f15e763def8200224cd413e857606ada35790ccc0cd2066581a900d62067a069f0eb485e38888e02240b47873503b29ab8c126915548774077381dd91dd60ed643b521c680ee0aede155b8f83508543d987b512da30d022f825119c8d920802849a4465823380950be0144cd848b1ec2c2aa963442c0742850142413b68dcf5244a366c198e0deb46b50ff303fe03fed1e9687f143f62f4283d84f7b40f4cf70e17648c9b5d69ada38200af7605d94100509348aaa440d810380892044a044b8399c0e6c0e6f4396238fd1c5e8e5b429d3d07826102618130e078a077921e110ef48f0b42343582864da3eec1f7c07e203ec21eb11f66bcd15a83a1880472a36aa1e8ebcde1e752ab716d18f6f00fd48f5b42343d929af4868110f5c88cb170f2826d182c0e0b4383246a524380d960366019202338121446f5036cc137448d60e888aaa444301dc50ee08774077383b780eec8eeb076b21da91da426f2429d01b295dbcaf6a413e85765c433d2a1eb80f5ec0e5cf4e209348aaa56d18b69011b484a84455815487b0a86e65244a36580c40c69e0802a088504da305818340e0f576e21b40137699fe0aec82c6080089334473011d075a4874952b2a33cd15dc066606a90b6e9e9c8f5b11c6e0e977a713d3b1eb02f5887ac888861eaf21ca00eb0f4e21c760e9b7a71088b07193d38871701ce1e9c410051554897b1ea98f4e10e600e660735039b90e40bd4c1c7d040143b003b181d940ece43a823a795c3ca1f716d18826d182c0c1a0705a383d1b2c06d0036881b840dcc0dff06cf8b8202adebb721c960eab7a7126e2155505d8464d22eb94ca40d5b42ef2199815dc0d4e06a901b1016cc0651431d05b68200a12691554881e040f811c411d408eb038c03b1c0ecc0ecf473923a7d0ea2874e429d0f431110c097b024b21b690db88d9606cf0382c0dd0209b09a321338f4641d2963b6eba216be0458023431d485afb20283083cdf83fe03d2d63763cce798c9bc61554888b038c038dc1c9607280398039981cd40e6e4390238f91c768e2e472ba39690a7404681e6f2bb784638912b4de53cc5439701d7879c816bf12028cdf18f843269271a9883467f232dca1c4c6cc3d34b90455dc2dd260090aaa44b984e350e948cfe453b033581b1c2ca90a49319b8200a2aa91764856c056d01f610f4287ac47d9a1d05144ee1f2110cb68e1934bca046bb235dd1af4866606678334c0cf80d52035881b101b1e0d4706ab8357c0ca2bcb105d7225c9e20c10011266bca31e378659d0800893342ec2111808900b2f456d817790c34f28a602a350645578cbb8200224cd18a4862843970f20d12e43c895c0aa659811cc04741e4821ac9199e0d5316df05d8580aa17791b1485f606678354c2dc41d78271a867c4333035581ab6f106480a3c7a4358a35990ccc0cd206978356c1b168e5208008933464d2f1b40ca29381065d08e6d19a406aa18f82239808e82dbe126686c443632199819a6068a069b034ec1aac0d5b034482ebd1734893702560c7c1185413981dc8a2798712e9172126686421dea8f0bd094004a1024e0f100191c86c04360a1b090ccc0ccf066901ac40d880d5706af01af018a48628580a82e685d54326978768d76433301b11266c176119348c524314232dc17d60c9a4328a8c290d88996606153c0d82ec2eff8191c8c8f5e060f0907080a02c4697a1a61780834ce0800893342ec23269782488e6023a024f8782c0c52431422f38196e0beb46150d76433301b1049b8aefe1f36138d5c0a819f1271406664687093342ec232690b8c0baa46ada1ab91abe866606678334c0d620d7e06bd382c8499a32690d8086c14361236190ccc0ccf06690334c0cf806b106b981b101a6e0d3206af01af01a7e0c5243142ef5d77cc85c617550f9b77c92347562704004499a1761602a138d56548524811cc047404030ee45176624dc0c3d202c088cb840850f814400a220512051302adc155c0ab202ad0eb7077483ba65de20ef090eac07611dd3bb23839301cc5d93cec8d77648e5f075f81e241f740f4a4799244650fccbba046ada22180ccc0ee64665bbb187cdbba8835723579199e0cd2069b819e81a7c06c21d800c8f8bc13ba29cd9bba28745039f9d93c29dc1f3eec9e77102e20191f0f9b03970ede119e6867a467ba199819a40cd60362035781b0e111906472ee20647c17610bbc857102fb0b0785d92311836d28bc649488c1e85d72356d0d5c8d5f43330333c19a606b106bf035e8764205d8464d219450c648cb722b504004499a2aa90bb0bb3f42390239811ce093f03b0020181014075a43a82eb4909220a7304bd8ed355c400c8f5dab21b111b16866606690336c1a760d66021b02c2d0b0c8bef05e905de8bc0834980d623b2103a922668242884d604dd209e864721b010d8286660667834980d2205280753a26e8242884c404cd014703a94ecf51fecec9e0bb08c9a5d9481f987654bb2e1c83a19980d6206c417100323d734005de45e7390a8bc10b880191ea65276433ae3191d3af91d8f0e41d0ccc06c41d910b8806474933464d4176119348c5f5c870aaa45c583fc81ebe911946ada1ab91abc866606678334819960d37069f01b08191c8c8f5d8003b9912f60c7307c3226e82428899a0267049210f7485f2062fad9b82002aaf063a68926555d81619105cd42e08008aaa4539829bc14d6178043330332c0d883ae6555e024990924bae847c321ee90900eb764f9c2e305da50ee60ae82eb810d848cd206af1965864d2323918de194611e4205a0b0223f975ad0400424001249107c293a71a82e20759924dc0ca306105fc904004499a11c811cc04910e9321f1124d049a45552176119368c8e4647a31ac18bc3aa4453f815001dfe07c803e881f500f288f56479fa39fd08883ab34537829ac1ed6af471ef705d85d3883dad18be05de463903ded13740a564379237991b2c06cc037301c19c494100515548bb25d4321308130c0987071d03a680f140ef24777a1de91cec84441d460276d0dcc8dce46cb01b306bac86ec0547ac0785552176114de0a6b077babd1c77d4100509348aaa42ec2e9a1103e0476076381d980e9c8e9f47392577c74e88a6f053583a995e8e1d520bb0ba711d058ea69378226680de086f146cb01b301c160dce08aa934683cc23fac15548bb2464dae9210c5c073607d303d3d1ecc8e8f42220e9301eee8a6f04cd02a2c148e86f04378a36580d980dbb06d584f40257c38901fcf05d8462f817790c6c5e120bb0ba22472983e380f4287ac43a0a5824747c3a0b1edd0aaa45378266815163a301d1224f411b768dbe46cb0366c0dcc06f006ef3a2786d5236ad0dac8d9603660366c0ddc06f106e78291d13b689ba146712be1c480fb39cb58e610733207f61d0c210a8088815cd4717039f9c8cc176171b439f507cd8e848741639ee0bb0ba0e1d058f5286cfb4ed82ec2e8281e768c5f22af39fc1d0124af949669030460d8305c13b449220bb0b9fd462f8177918e4e6de71203dca15548a9f04dd0b5d9419c8c1b060bad46828d01d111f360aaa42ec2e6800bbc8bc705e70e72d73aa8a9f04dd0e76873c0899e0828236581b5412be1c480f4784eda1b991b2c16bf1272230cc31342aa913340a8b1c49840c1cd8c12691e74899a08180e2400f5c85b002382237d115caa0215548bb25cde03ce913340a8b14d7840c013b693465c48017f00f5c901202d832259cdb01e7913341030095f0e2403e0c326918de0651436221999c83c2aa9153e09ba04eda1b991b9c8dcf46cb01b301b3606ca06ed0382c0dd8070c06f58b50c567c176117660636064d218c90ca2a25e0d7d0aaa4537829ac732485d847b52bd1c7bd4e6310bb08beb02ef2317c18e61ed20bb0863802ef2317c179c07b44313231bcbca4100509348aaa422481128112c0e67071fa1c851c5e8444046d236a91b568d960366037681c1606ec08aa87589157605600286213b04fd4100509348aaa42ec23269157c056202b20e4e10892044a044b01c981cce0e3f4390a38bd088839421ca42146818be05de431b031c80ca287244362226e80ccc20ce46bb036580c4c8dd7596126e047232455513340e0b518989fa82ec230cc17d6050e42ef2376d18be06cc137021c188aace4bc7266391d47172e4c471f439f91e7c8444170213d085d92326d0c220c2603d321ec50e8c844409e8236ed0dbc9a0346cb01b301bae0ddb0812a276850d4e461085404440ae6a1ce1734c17611934b8da09e8083040e700e7a439e239cd720c8bce1c83a19980d880651465b85afc3134356ccb2c1001093485d8464d217790be4063605f5831c85cd2873e44dd019450d888d8b4333033481a0c069006ad835d80d7c0668068f087c4175eaedb4313218c90a30051c4ae22309c0a340826025808339102c84a846cb020e812b60dd7090e050086dda36f95c080d9606cd8b7c479d424cd19348b8b02e302e3c0e62076103c483e7c1f740ff207fb03d7d1e948f3247452446508880d5b4357235790ccc0ccf066901a901a8e0d7e036103239191e8c6b1c590b81027a0e2b2155485d84537829ac0f74af471f0d05d85c4983f5d714c8bce05e90b2e8555217610bbc863248a3031c817de051a07c322d18153e09ba03f82d7710674c24500dc1001104e041213df150408012aac49691155403705cc12b505d8464d22eb92d7e0d5b46af2199819a406b103620363c0d8419a64328a1870590a456e0c1c2c6e08fc0c6b026b0a52823402d7c6ae6d7a60ea48a866a190b7b4c31053470cb042a02220a46474dc919c3fc411c41d2e0eab03ac01d801d8c0eca076721d690e708e9e5baa8eba85bdb840876fa1c680e920e7343a503b481dbc32bf6a0104bc693f2e07416b0906045b89679c292303c382e8e3b079903a6d3294e0f4708085340533838ec1d360ed35c008cdf18e4435d80d7c06c00629218a14c308c2a06c5a8c208a342eb91934ace91ab705d8488ca3cc91ab686ae46af2357d14ce066606678334819a606b106bf01b081af40c8f4629218a1179c451a557c10020800893342230223846b446a833e4100512649456436d21b7115cc0d9606cf01b280df40410457d858e841f85b88533aa7589c6a19f119f68cfe43330334819ac0d7606b303639af441005193685d202082cc9908cc0afb05a9219802e8c2be82c742d6924042aa917648c4606db236dd0d980d9b036901b881bf6070c036b0cad012be9140446da2f191736056602af02fd80bf40c3211d6a16a02cf42b98274c8b4f16350401424d2aaa822aa87ea4705a38391c1e8d9606cd81b401b540dbe06cf8237d08e08466046792628263030a813a68c4e428104f88a1b2ce885ad816b83a141761186e0a07050301779098c04f8496809d38328a177918740c2a189d0933464d22a58135c35e51bd3219981996068c0347034980d8835c945178d71d0d0c8cd20699015710a8809464328a12c41874283e1a140d2f06bb0d7984e9c1269155484a85adaa1548185e897615548c9b454782b3d153e0551027a032bd185e4d3a1494378b45ad0d950644e32bf12338d4007e5cd9d06f060fcb5bc3216b07efcc89c657e246769ef05a11ba981fb80fc885b01bac83d196af636fb47ada152808d0374c0200a2ec911be8daa436b236581b360dca06e9837681c160e1e0713037cc0e2009e7028621439213c124d1afca271810a40620173282f190c820b1a45ef86498499add540ee0b6016c43088705c3ac5c85af83fbdba6c24cd0ab88a8704b389469b11b74382150b0911a1486864333033480d880d321b9387a49b91a10a858488d0a43432199819a406c406990dc9c6e4ab72b076fa9ba90874043e0365236691b2c0d9b06d50371c1bae06ea5bd92863444381b29248ad94e1934b50f4145076a444387a285552aac82280add206d5236ad0dac8dae46cb01b301b360d9e06d9036ec1b8c0dca06e9837680dfc07040713038ac0db006e2037201bb01bf60e2a06db837cc0dec124d1b700279c6df20acf42a50dbec0ed4adca0f450a861ae0a0a2855522ec9157436f1484f0b0956a1a366f0ed5040145552326d1dbe87a25abd83d69317235f942872a91d102e06200427832bd092c854911f7049a45552326d08b036af076fadb31157405480547832bd095088cf05cf889046d9c233843102312861f018f18d842aa919348c9b4567ac00d098836bc027a03d6913fc89ae06178274d195e8d0a465b15c88200a126915548c9b42a902a9809508caf45cd830bc0cb4895f46332fb9824d22aa9193685d2084f0bf195cca350d1b4e012a1151e0acf5801ad97d13ee04f4423402858154cc70215548bb2464da233c6d188aba02a4032bd173e096e424622bec163485aa42b9030f85e342aa9159eb65f42a904f4855522b1c14e40a6e053b0d8c00ee80ed743b623b781dd6365a03b82d94d1b548d9603650d9d01dbea8636ce50b5b05bd312082c0816c45a0eb0b26af60ed64cc50d7e50a1c8afb061f888c858d41761176484d604d9828790bbc8c3f05e38bc68200a2ec913fc89fa461735ed85ad0b3a108543654076fab41da764d4156fbc2c9c6c940edf45ad8b77d5bee842a1911045003b8c16040b62363a03b524b01657e8877043f883d90b5806ca43b8a36586c540dc706ebadec9abd83b596c64077142d60cff9657e2e6a67f9103c5ac52de19913ad5400b580b5a03e12d88c7b9c374d0dd48d9606cd836a81b3420f6207936010499ad86d126c08fe6c3b0620195f05be6a8f08775897093344a3211e0150e360e1b06a2638131e130104eb24af11a14854c2a1335f5193509d74685a1a191a1c8ccf06690334c0d220d32067b0a8e428e416685a9c19f119f686660669034280cd01edc4a202c239afbaa479764a1439187e272e28808ccb43342199819a40d2f06c58d43c2ae426a9178c88375b6324321a150b5f257f0b5a1abc18839aed855c84d735d4824d2375d57cc8d960467a0cf8555228a86bac9245257d04c604f704e546274275969ec282a09348dbb249f067c467d233ed0ccc0ccf0669034281a4e0668068f028bdae3c1a381a4cb7b6080089d650ee02939468e041e65c30d2f434c234c90ccc0ccf06690332c1a1e068e068b01a440d0cd6be09348aaa464da36ec1c4c23b60951040044c50274d439209d7440b220980824350c44f7a1461135c279a0800898a0543015711a5e8698469921998199e0cd20665834580d220d7e03430275d43920816441301048147e84fa4615063082a2016f9aa5c10a80898d61e11de251a13140a8604eba342926d0342e093484581378a36a924568d9604a3918c854b026b89bb416f9abbcc05462944d8d5c7a86b4497d144099f30b5393e72ed698edae528499a176119348bba062b0315c193e065003f423f6d16b62abd1aad0d56d55788ccb43342199819a40d5b067db55389e9ae4f8499a33cd0cf486660669019f01abc2742128d0c070605a3fb85ad821ad71bc26b8152c4af265cacf966a4ead500356035793d6410016a743527433301a701a9c0d5205b30d45115eeb52e421101539a9c4d4d10cccd49e0d000d4e06a9035fd076c17611a9c0d5205b30d45117de2dbe0800b527433301a000d380af7421118ba86ab0356d3d6416c1732c82b464d42ec91936afc85637a1b691b74a07d42bf036580da00bc6471301c4818cc68a2170cbfc211fe2dba0d348cd603580bae825d198682a6065182d8941d884f1c2a84c5051c82ec22f482b8caa6c200c2a5905142d7c95ec5afd202c19a10cd4a3f3066903359906c12690b0234fa1a7ba252867ea3b9e093484a419fa8edb9a648772978784008200a382d1c1e8d96036801be01b3e13af0b1934b915550aaa452d02b1c699486420537014e814e4076c4769a3b5d59d0b4d103b52c099644c077142d80b1246562909e4705a383d1b2c06d006d50367d912ccac0651a877044d7016c4585824b81dad33bb0eed049a4555225ec67e8894704a90d27c695c07f618e42d2ed14e60a7607f7b4a1997d0d2e119441459912c1e911554851604570508108e08daa46cb0382c1fde427a164e0aaa597d0cbe1694887a6428b022b808e0a3aa593b329243d223fbd62e4ca485f98ccb61266941c09c5051ac128cb20907870d08c692a1d12115e665a15548fcb5a28ac8981856108846bb235dd0ccc0ccf034601a800d880d4702c88d1e10fec0fef07db03f7d656285b01a2fa28b80f308a670298014b857c01f0a0fec32b1420022aa919348fef07db03f7d0b60345f4517028a80f308f5e567422a685c0e055c440b2caf913d6083e026304e545dd619460802b45a48aaacf89102e47420800879856742b81c102c883a05d724740213c8ca2155487f61a1f03f59115e05b107f783ed8687e0f5e4515011c145de916b11158bf51119622c665bb19b527310fd64457816c4685c0aaa47f783ed80ff0853205338297c1ee6879843e1228b85558b7da15548fef07db0b0b0670c04704499228b811ee079842980f7385552296814e60a76029c014d868368b2765bb3417079721f0165b41ee2644c0c2b0844235d91aee8666066781a380d400d4702c88d02864621e720800ace8570382059657cb2b7041f01318623e87b4451782a5c910c31491854cfea1aec8666337d0628430e030d9185428a895f42ded9bec39781d7ccfb61764ab1d092681639210c23b7192f0feb67b90aaa428b04b0108b00dab4d870b3b892286fe8200a8fd828a4163a0802916b08aaa237d1c1e8466463b33d91f97048804872c4b8200a126915548bb259d322b5c0ad807c8020601d0565ec097b02c621be11be48df3437d236580d980d9b06cf036ec0da806d6036e012a167748a5a053b03f1d16f6ce9609348aaa424c224c9211a890e025a028b80a2c0a2a07bf2236d1e5687a143d6211690a5c1398454b02c9d1d14ce903a24c8c5676c2aa912f632fa199722c9c0fec3389452d029cc14ec053619cb88ca18e44bd38623e879c47c5a2a181314328d596c826b818a491b146bb227990ccc343e66c20fef03e7337f836d21b711b2c0d9e03650382c0df4b09666f6232818b2250705d7410011554ac2c19b3a104408ac08db4238222d8145c0a2a17e6251ac102c8fdf47af22bcc27308c3b0a5f8b4b8200a12692904334c0208245dd612c3fbc0f9c0401599cab0b0668c148219a60104115f6058e558ea42791c168e0e46cb0366c1b5e06da06df099c047dc1b2956ba0d9606d781b6811f624ca0934845605730236d119e04a846dda36f91b2c0d9b037c03838213c2c7a1554a32818b225afc273007f847af2bee0145412be48b5879899940fd68555229cc14ec0f2e57e10fde997c21fd9991c10050d9406fe27af0fef663d0aaa4365242591b2cafda0f9c0aaa59498c8c46580840159862205c15f6046603fc2b170213cac590705a236d1b2c0da708b50401424d21fe1563a909e4705a38391c1e8d9606cd81b401b540dbe06cf812a1082088cf041908db82d8816c01facb2261fbf05b102d801f61644c3ece0bb096bf0629218a13dd00c2a22dd06f846f9a36581b3606ca06dd81b59912c16c415cc045617dd847082002205923ac21ba106c2baa0f848f7343cc28ec10bb0b28d4615026cc461485de42a60901c6b342059083884c44393049a437c237cd0df4948246cb0366c1b3c145906dd81b580db808db4a0a04a8991332a89955301c8200235d90d78866606690332c0d0c8f860800946b1578b28d85d922f6c17b4107265503f2e651a89b365210caf45cf031fc187c331a08542ce84cc532651952210a859d0a29e1e1c0e5e03e703fbc65381d1218a4a3e04b168d7683b922aa912f60ebe07db02aa965060fdf5579229d80ff0a32849012bfe04c508725945caff81314274e08009088461582628150c12f246bba10489a7c2aa9158e0516051503af80800879843d223d7959d0abfe0a358422118560d7646bba1998199e06a006a3816445c0e081644d78c8c40ff0add807b9a26280a60274e2ba607ce0200a2aa91764b24b4261038e81d340ed2473b23c2d14e60a2e04bd816c0268c86e646e7a1ba11b2c0d9b06cf036ec0dac06dc211f0e5e03a22100515548bb245170c8d915ae056c075983b791f668b1b4539825ec0b6006fa553fa42dd1b3c06dc291f0aaa43b9229cc12f60ebe64610b7b49012af21fbf0aaa45d9217880ecc0e8f4775a3f9d145cbd260b7cc81e164e822609348470554c979a8665a19a10ccc0cd2613b0e0b06e901005176484f0553b84f198e789338499ab2884864ac6e1996866843352199819a40cd606bb0362c0d680c52580a86288697a5068699cc8155ff62eba63e0941c290b2e415b610bb24237236a90dac8d9606cd81bf81c160dcf104d813c133f085fe03000b5398ed0c7201da6b16256ef31ce03c30c7803b942ec919368c5a062d83a3d0fdc8fe747b323ffd311411405577044b0b5ecc771238c35d81b1623940c51245c576baabc98e882ebd1ab6a1765dff2da3176f114096d1846e955e0b0b82220fcb8499abc4d126ca8da123607866391093344a3222ed81b42e1d5b442aa962c8ad0342150c63514b40a76167687f88657a1744173605aa458705a0855523fcc0fd887f14745a1ec15b46097b4de30aaa43a3225ed7f24126915548c9b455d02a3c0a9004a84657a2e7c663410050d940dda0208226ec50f4375d0dd88d9603660382c1b9c209b09e30401424d22aa911d408eb03ae23a7d1ce48ebb43a8a25ec0a2c26f151758496872f01e911e1c0fb6075f0c61048ce07f857dc3183989003fbc0f308aaa45158c5c462ea87f618b981fe10e88ada3155b8665462543f7e48ce07f84b5f8b3ec629410011266b0895789a24d812ae308a184d82359107616bf03142a050bc243af81cbcc58662be24ce0f9c0feb62ab30895789a24d812ae308a184d8c2d046b42aa912f6051659510fb662a7234c0b3d0f0e187a8c4706298842a16740bead3314100515548bb25896229cc3bd20fef03d223dcd0fec0fd643a22266812f611d109a32276d0bf82090082401fe159da8a5f189681f091fbe905f16e904108208213d0116427ea2d7e671e1fde31290f312fc1413f2fb8189001fd862148fcb47eb21d110ff085b15f8d2ed75bef0aaa453b014e03de42aa961a430fa188b0c44914ec1fe208542ce813bc8bed073bcc419139c0530188383fbc1f968fd657e6074483d123d195f981cf2468a2eba1fde079843fb02aa93bd207a447eb21d110ff08fdf44bd8b68c8a04bf045d741e911fac8744577007f88200224cd6112af13449b012a812ae04ac18450c26c08d888d64215020ec616830b91868a5afc0bb08c9a4629218a1502814874328a8ed50ccc0d8b42f402f380d200cd2051f228fd1a3cc0c60a64b3b66162b0ce452faced8b5f832690c50a8140a43a19450ccc0d8b46ad833480cd02d9f07e5a3fbc0fec079847b9a1fe10c1c9b924182ae040f490aaa452d029d814e62ced0f391436578d06859823c3269614416bf03142a050290e86514333036290d280d2f0667829a81a5c2d970ab90933449b0255c6114309b61350d7606c594928b5f0ceb82002235908d8883b1761aa050290e866606ada0bf837321ba11b2c0d9e0365036ec0db8ad7a2f0219c60bb08c9a45d7a64501ab686ae46af2357d0d60afc10629218a10ccc0ccf06690334c19ac0ccb0338819f01a0e068e069301b100ce00cef034881a580d0c0d2a0361033ac0d342ca918180c18546a4865145e7032dc64541001126685d8464d28d490ca28bb302f402f38196e0cba12468c10d126c304744ab022680ab888165819029a960680a2f0529a1084107c235e080088d64236220ec232424cd128cb0365249822dc136e303902ae229485b2c2a2a0ab0303558188a3e981004008517a0328200210794b149d8d14b614620800893358150205911e68953290904004201020a86034235a15548eeb03b521dc10eecb01e1ce708d656ce08d7828b0b0e108542ce8512f0400440b2231d104c082a08d905d851fa0c9a824d22aa919368552025a025ac159e8a1e42a401358195e8a5246358cc6836d2b6855844826d06cc2aa9193689fa428022b3d09e88c2f33dd08be33ff05d8464d2356d1abe8666066981ac40d880d7a062928fd03144894841362b08024c224c90802849a4487812242c0e890e116608b211f70aaa45d92326d184c0fda43f921ec508b011404234036a957cc0d9604ff237681574b13e0802849a4238242581b54841046cb023d9067c16c40fec2fc457e307a48b03a67e9654862885552145961b41fe10f308b7b5f710d5b46afa199819a606c406bd1492836b2427c2c6410684d54299d676c16c40f48af721555042a04438beb959d0ae3707e92faa879b899895f540b7a48b906025083096f025d02ad8271a867c467da33f90ccc0cd2066b034281aec066806b3036385ede86020314231492924138116548be2108542f58079723cbd1cee879043c8a2d7c08b02e444dd52f7c079721fb81d0c8fda07a321fa95eb0a34703f22b1705ee03f7a0e88af7803cc2bd547e5c16c40fec0fef05552bdc00f488516161b07f885bda34397aa01e6126c60628462924e0459522f58421508d1c1fac8401455523d791f96874447efa1e91145405b111ef28fd85ba44ebe0bb089d751b993fc91a3a3a98d799492867da8c209b1c36581b3c071156790b7b59db066806b32f3a8ae406c08555229cc12f6abca18be48760cf88cfb467f2199819a40cd606bb035981b1c112929250ccb035884d8d78dc176119348b9a4cda866dd1ab48666066981ac40d880d72125fa19450bc8bc260bb08c9a46ada357d0ccc0cd3035881b10486c8d7a0328a2fa8187428b90bbd05bc5a1f2abc5a23144059d10c9a4665a19a10ccc0cd206bb0362d78442e69175c8d57466786ae841d88c6854d02a6c2b881487433319b7861d0c4f9775065183ed2f038200a1b281b4c872a5e0297810cf9074445d72356d1abc8d5f43330334819a60ccb033d033ac2860b9c65c78aed728610aaa452d029ac14de077c477b283b1150e83de1536282e0a200c3a0c510dd74376236580d9806ca0705837384de4a9ee088824b4555b93d086370c8e892409db86b7835d80d8014500c4d17811997040042ec22b4815a62c1e5cd28a5a02ad0155814cc05340298829785d842eba1b2e8d9a43660366c1bb606ea5a2516bf0c5105d846ada35791abe866606690334c0d1806b106c7834f81adc0d7a03142313d0c0405e4175722ed85c68182608008aaa42ec2b9d1097c097f026001c700e98077e03c001e201e2c0f1a05db83bb91e3c877c477b2282c0c128ef3454f826e80a282e931409073a85552ba094de486ca46cd236581b3606e606f5036f81c4e04ee49e804934159e854602912ae885552326d5a30ad2303732373d27a00d9606cd81bc81c4c0deb09268ab51696c17610bbca6422b9504004499aa0c4507c846c54160946925992be845b08df83ed01e19729423f80900b93a08028aaa42be0170454acac591629a1be112f40d9611fb0b8e0238410010bb0897e04bf83bb90a24274a1856313e460e88ff024082eb90800893346ada35790ccc0cd20665819f00cf413da102d112b5bc305de431b06518707aaac90da00d9f4de526525c750a265afb1129191d051209b1ace88455209182892dde854f826e8296410010bb08ad20569858493c1017610b0c8b0b42fb010010bb08bae532908c1d1ab685de44238199815bc4c6a2732357a4f9a1b0a0ba42e2a0802a4b30d10882210dcc8dce46e7a36580d980d9b036501b480dc40700170401041119609bb046d2747c242889f62319099b46350400420901050597c36f934428d9b07071155824d22aa91516099a0567a13b90aa40508160384a891a3addf92710b4615a4606e6489526708373036681c1c115541b30a2f149d0aaa518e211604de208cf027a0b12d269c8a8f1603a30b84d542aa91454b02216b6060859d1060811a3ab1584e7810c4114e27ca170e9aea1554aaac0537813c155e813c60d94aab01b3504585b91049a4555212c00950acaf1757109e05c3adb08200a2aa9176493d044bd036ed1b7c8dbf553f836581b360d9e06d50375c1b340dd60237211983186841044d302b98178c8afa16350aaa56160450127a0897a06df2a9fc1b360d9a38270d1746690692936aab0682341d1f86d5268991b2c0e0b41370933557789ca02364104822a417611f6e111949a985de82820a9e828c051e8200224cd19b60ce7068301a401ab605d642550255c147e846c446b287c50992083b0871065c0b6d05d8464d217791acc8cd206c58a990328ca531568c3f19181c1f5a1d1c87e842220f3685bfa7828200a126915548c9b462301748344c2d23100da4f400dcc8dce46e7a36580d980d9b036501bb80de420ce4376037ac0e2c0a3202952b4cc11b4884b0467010410950899b054781401159e865e032c0cca90f284008333033481996144056211155490b20cb860d84555182e0e0b4924036588ac44bdd68cc2ec919368c4605e32b4d508028bb24455822b85a66041054f2a232c17f4478e0a0086580c310401424d222ac115c0410424504a885552326d53be8c670657a1544159e852014ad0c5254ea9e028200a2ec91b768dbe46cb0366c0dcc0d9a07070a940278c88f957842ec909e284f04a09a267c137e485e13ce143248941002170e9b925a060fea0b5f891700c508c52567e091bc48ce1dda0a68323a0a68323e488a176212360fea122e0919c2d7e0c5243fc29200175c85d8464d2356d1abc941c03330334846a886c4036102f380ca28c6e19150c9a45d72512c4686aa632b910933464d2addd0b782cce4251029dc0e4c0756077d83bf81f1c0f9e03e803e98193c2b6e55ada296814ce0530029703ea91ed4aca305bd07c985552aef059748b8b039881d840f120f9f07dd03fc81fec111955a72adc5284a8a760298014b80f74aca346cb2c0407f58b26514b40a670533014c00a5cafd21b2c0dda0a1d0c2713fd0b9704578151811ee257e4de2abd90a1d143c193512c042d8ac2c85bd0fd283d423dcd56d01f0a08bc1498507d19b50cdba8978a4942ec9193686100613134e8499a5094583e2c1004a32b239164e202059070aaa428b0221d54941761548a99b502a7018a118a4ac2011b7217a04ebc18680c6c32ee0bb0aa4542a708a3058f80628430d2c3b82ec235d90d78a2964333033480c340d8f0343032ed0bf0275a0c3818a215f616aa1764a252084f0581c4cfc86da436e236e940fa8d9606cf01b401c4c06fa03890493416368c9745ef9bf88555225ec14ec881a1b5486d646cb0366c1c160df346492a7f1544858e862d0316c32542ec919368611061314888200a40d024d436ed58888d960455836a8238410051b768dbe46cb0366c1b540d9a046fa119820841779456613790d6305b1586d05be0ee52c2c096024f411b768dbe46cb0366c0df00d9a07072c2586d521b591b2c0d9b03650382c1be6109e382709d744eb2263c131c4c06480e1a1a1934abfe09f5a275d0ccc04c606bb08de00c5090881185232e913042dec3d44262857fc275e0cf88cfe4333033581aec0d8e03142af20629411a046f42aa90a2c08ae13f52bd8452d0299c14cc053002972bf7868521a190ccc0cd2035881b100d784e061fd6afd21c3e05660c9507ce075f039795f842de87e9c3c380ee487c245bd2be08713a1c511b3606d006cd01b815af4375d0dd88d960366036ec1b56a9aa1f968fb603fb03fbc0ff0ab681ee712454de311831b550933464d250940bac84ac02e60af24548a8628465d018680ab8a260434c28d191c241731532c176119348d0a11bc0275d0bd02bbf465d08acd1b74194464d424cd52c8326a080085d8425f025f812fe04c1038e01d300efc0780078781e201e2c0f1a04038176809d48d0a4685a1a190ccc0ccf066901b1019de069106ab81ae01afc0d3206af01af00c508c5245bd83c79572c05be0ed10aaa448d829d8570608f315c5a14c00a5c0ef643be2ada15c1432690bac8b9a4328a18c021100cba028f21e295c082de83c14adf10a60052e077b2ada03be4ade83e98185a193485440a15865182002176156d4897e04bf8acd0275444651ff48a67284b0c9a464f03b6914ccad6e1fd40f9b56972b5d0a0589b91213c8e0b4707236581b3606da06df083055784367d41689aaa0bb0a02c4697a34c91a66866606690334c0d62226b0343035e846ea177a1dcc91194533142582ec25afc0c508bae46ada50950ccc052e06a7035480d6206c4159c82d98488a177a1c160e26084f126382ec2326917662b330ca306c4292527cd0d0d0c9a4b5f8a95c080085d84b5f818a118a48bae461d017a01ab68d5e4333033481a0e0d4e034302d9809d4a242442304dc884f2221c8c34339c1aac0d760236231494860175a0d0c0d3e04eba2759469610020800867a034302499092489d744eb210590e641b6923faac0e44a41607133f22ec90db486dc46dd281f51b2c0d9e0368038980dd007120926813c509e0a41e192f040149440bb282d8141d841f0816915e84019203040083732373d1b2c0d9b06dd81b58cc94126915548c9b4365236691b3e8d9606cd81b401bd40e1f06df0389c1c1e04a849e804934413605500324a2b3d18f60a8e195f09335562825190cf88cfb43330334819ce0cf30334011b1518ea0fa12668bae5183a357d09620cd30675a83e841f8af7847fa242892e84008200212490b0c884742df0dbe46cd836681c1c26f243e50e0b4707236581b360daa06df199282d8aaaa853309d38200a2aa9145c044408aaa382d1c1c8e0f46cb0366c0da00daa06df0367c27a00470485aaa8a8200a2aa90a2c0470446fa22ac119410420b62058c437c237cd1b2c0d9b06dd81b58ccbc115820841269213c8e0b4707236581b360daa06df08b85119e12a254e6126a15548e77429d07488200a2ec9268c84f042670266c9434303c4e9c80807eb41be11be68d9606cd836ec0dac04a849e823d390100f0789e8231c85d92326d18b40c5b192d230547450bae464d2356d1abc8d5f43330334819a606b10361035e822520c8e465b862882d826e58200a2aa917648a2e09a3213c1137e09be2bc706c446c5a199819a40690068f19398555228a8286432690ca286c446c5a199819a40d7606b304d8c46f00c525187a30a848fa292c2ae4131051fc326953808a5a02ac014d014cc053114e4a193854368b7f021a0a8a11816a04a080085d852cf02eb948b88d5f44bf013000bb40cd312ba88d5119d6872e542ea8461f9c8ffb43070f3395092a84d0c1c0f1e53a5078253a50eee53a504004555217610b7c259e0b5f82eb91ab686ae46af2357d53a0866606678334819a6097e02600202c0bb40bb7077723bd90ce20cff06b7033ac4aea060903bc218a146a88c524545828ac1334281402e60309c538ca0fa09348dbb06e3025b82544126915548dbb0379012a10aa014b20dcc86e846cb036781c4c0711092686498a4c08269113411b20bb08c4f45f30c5282df02eb91ab68d5f43330334c19960ceb0a182831864d216f81fdc5e0e0854091e0278a25691b9c844c335b040042ec2a5b512fc097f026001e30101605da05db8a6a110ce09d24343233481abc05be529706e646e7236580d9806ee0378828cd378424cd0b7c259e0b5f895d45332294b46af2357d19a40cd3033d033ac124c895308d90933421a02eb91ab686ae46af2357d0d60866606678334819a60cd603388363c19fe06b806bf035b80d840ceb034d0521d52f48aab04ab0235950280628465da31b8304c32690ab88cba032e018a1189e8609430b21919113e05cc04ad211e0319452151ab6a95d43330332ca184265c51fc227c0b982cca0b802eba0958142b290f040042362a0f911340420102d04004499a356d1abc8d5f43330334819a60ccb033d033ac08d8a83e444d0254c102c8420123f28370499a2ebd29168957033d211b119a433aa515285be149f216b80f3084440e89079843970111041968744535502eb9485885311ee704004499a4d8d0d6286b443330335819ce0cf306ad819a8524885ae141f211b1111c19ca522f292103b92221c3a24299948fc8368493416f8124c872e02002a45d11de4f520e928a6645b304004499aa3cd1ab68d5e46afa199819a40cd30665819f00d62067a06758251926c628fb42d70a0f908d884b1045b8205910540798444501dc90b7c124240c62897545da23fc0b7c26aa0249214c545ec24cd512c28a95461025190cf88cfb43330334819ce0cf303340a358517685be06cd24a054d540d9b071384934403828d9422201e4951ae3c9a1cf6873e4298a6eb82d70a0f908d8a8c346cd24a054d540d9b02df0389c249a201c1463a29780a621ed20800849244932108120fc832c3cc4a2e10a6228b2145da9aa80f2484441cf720cb107b0e7782f20c4f94588832c281620f6073ba3b4d0b5c52161b34928146cd831ac1c4e124d100e0a2980ee4888a0f312063512f05be144c023fc175c849242d6033cd0ccc0680034e035484f560f264222073e82d70bae8ae98ed38499a181026c686b14359235990d68866606678334819ac0ce70685034ac1a5e0d56033901a041a4e06ba0364033ec1b16066a04a32a19450ee05d645d5a16b80b7ca18e1b34928153550366c18d60e27092688070463205d643120a1a115560c9a465d8651864d215710a9c194650c28b5a1735140b107b0e73820023269508c8d9a4940a9aa81b360c6b0713849344038231903e122a5c0ab8a26d040b21945414809d2465da26b80c38284749fd08f49191c231ca854502c41ec28420a428e7391e919b793938a0ed0c103f2e0b5c235e12668ba62913277f53e2a16b850523f2e1ab68d5f43330334c19960ceb0499a235d08d8a46244aba0fd8258822dc483e124208008933460582dfc5040880e0407811180e689dc20800893347f709f2c502a84080204811c811cc049052a6a10093e9a812830e030e823241001126685d8464d29fad126c093a05d72356d0d5c8d5e46afa1998199e0cd206698332c0ce2068c0362034dc0cf40d3e06758235d08d8a451444d0227c12a6097f02600202c0ae2092642c2215580aec164208c927e5477d884010d62866606ada09f8200224cd175c8d5b4357235791abe866606678334819a6067c0677819e819d60946446ba9f28236410010bb08ad20569816111a7c8cd206af0bae8787a748825888c1d092085310415047a87f701cb81554a7ad425f01df81e2c0eee43c121ce916b60c0e137923c791b34853a0940a9aa81b360ef64713814c4249a26ed4ec927a71f970b9a17570a97123302dc949282bde16b60c0e06058301c16fe274813caa3a5c1d560ec6074da95950e708ece452d014c44de4a6aa0ea50aaa53c0a9e0d14ee0efe03e301f401cfc8faa508029bc90a7406b15355019981ed48d2f0298a02c83ed0994908043c9c4ca49bee0f308fee13bc277a83b7222183a041dc9110c1d120800893342d709dbd101c080f022301ca9479284024ed00eda077301da00edc074913a00edf8555229cc0ebc07864ec1201c0ef9093344a98255851f49d204e888a77077f01f180fa007c9500ca303842008d9a47d521ac51b3626aa0940a19981c4e0f6a46978493440588a5b100e0f7a87db81f9922329353420127411f972652225305cc175f07da0200224cd29b6a1004358a35990d68866606690335819ce0d5606ad833ec0cd4046c5395224d8116e05d6440b282d45cd424cd128c895726f504b804b9025cc097426f9138309c751dd48f3644430e8e8499a9c581e4e0f32071d83a6c287e9bee4e24271043a4a221839c438cd110c38ba4e068d664669033ec4e1088860745039f89c6c3b681dcc4e361ddc87684443073a820029bed2ba6a1004202010180edc91160e810796479521008303018100c1007e8039501e080eb48f1a41f4100608d08c7215548a8b04cd0a4782df01209183c1208249483fc200c18d009a40c2e0be320c14ce1057c0b1d0aaa53628bb2853b029cc3ce4100509348aaa4224822580e3c8e46471fa28ac13340a8b3bc50aaa45d922b38159620c146dda36f91b2c0d9b03730387c1c1c04f142782325d483c19324d748ace1060a36ed1b7c86e046cb0366c0da00e1f07072663933e849344cd4267405d921b681c3e26704326236f90dc0863406338366c0da00e0e44270d9a497ca66a8200a126917648ad702b60394c1d6607c807d723eec1f7c0fc7440d017841e568f6e526182c6d0df086fa46fb236581b3c06d006dd837281c4c06dc0388837484182124d024c224c90c9888f70523012a1121c4d860c98988641830d9f0821223008030e264713a1c511b2c0d9b036801b681b3406e04ce10d9606dd8382c4cc00401424d212611264847c047b943385d921b291b3e8d9603680387c1c1e243b0c9915d31031879686dd21b4121ec2aa9145c21fe0e1507ea855521e710e9087fe07ef21fd1145c116b228106b146b32199819a40d5b32d10aaa439b01d980fdc8f374747a3f491ffe8a2e3855138d4a21264082ec22f98a82c12e012e404ba055984e350cf88cfa467da1998199e0cd2066f81a281aac0d5b06bb034e81aa60d4f06b3097cc0fb413815080032691754865145cd210010bb08c9a461588424189e8b66065b82f980b6c8b6f44238af78200224cd0bb0a4f343010303c18140c060607095704bc484b804b9025cc09740ab312f7025190cf88cfa467da1998199e0cd2066f81a2819e40d5306b3097cc0bbc8ad3056b0101816dca4d84639890b82002176112fc04c0040391d48200224cd1934840802048239808e8112943592333c1aa624cd16df040052cc8966d4bb884080204a51692cf02eb91ab686ae46af21998199e0cd20338819f01aa40d8f06bf01b084b968c9a5266a4d8820022aa90bb08c9a528b212f812fc04c0038e01d300efc078003c403c581e34080b077728218499806514779a31b80a2824b312d5a153819768c47027c21560150c06320c8d09334555225190a882575027c21ce908c40c2b04bd866f81e0e91401e150d16466781ab85d741da00edc945a0a68256503ed05e04080085d8433e01a000d380d520358844a512fc04c004038202c4ae68bae4499a32690d5c8d5e4667833481a2c066e0437a194518dc257504a3223fc0a9c096745b92117857bc1510113c27be1266a307447f825190a880bae435723579199e0cd2068b019e813de8953124d04004499a1761081004090239023980bbca54d092304004499a176108542503128aa94b84a9884080204811c811cc074942ef2124130001ac6080085d85295a2eec0808040603b721f590a6804441183a1d0111fe25360802a199819ce0d5606ad811b1175e84501735089e0236233a919d68cd20669819e81abe522e12e604ba0ae68edf8200224cd0bb0a51644bf013000f0487684222014d00e74a307447f85e010ccc067c04a321510113c046c49b509ef8a258bae8499a17611da68e9b077703ca812e6053402ef2512c460e86b146b3223fc0ccc0cd20679833ed216c1761123624fb03cb23a6c1ddc0f2a127aa06382ec222282ba687d603c101d68097413fa0bbd0c9a43af093502d7e0c5246150194518dc0bae435723579199e0cd206bf01b088a1c374c1bb487460db486dc46cb036780d9406e828270c6e064722dbd414a1b02080085d8456982b582db43269156c138d433e219980d800c8e46370651864d2356d0ccc06c406c78194518dc0c3a054d8cbb87e3a2e1c76f438cd170e39ba0bb085de430b02f98627c1d25170e3b3a496608df42382233811964c72344c4b021b5486d646cb0366c0d940e0b06e7a0d98d108689827a040f2493e0edb077383b4d1ce6877143b521dc12ba61a2622810b87103181e710fe8874847b3a1ea11ff60fab07ef275888a04509c2ec49240499c30d815e42d1a096204b210f788d78200281d9286c2439464d0aaa464da1b991b9e8d9606cd838981bd6124d444716bf064d231490c50861411fda18680ca286c446c5a199819a406be0360035988a345afc0c508bae46ada19980d380d4e06a901b1029249122417a1dca0800890704b3a10885b9410011266889a04a98205908401242175c8d5b46af2357d0ccc0cd2066981ac41a7c0d7a122586288200224cd11340953040b2120424844e688a744564447e2c2e19348b661221865182fb02fac2db43269196e061a02db22dbd09022bde1764a07d4633818d1109c13a90a5c042109b90c9a43620591d153619460ccc067c128d093344ab816585cd4522c4a3410011ab68d5e46afa199819a40cd30665819e819d6092649e9811b11054205a0be078620800893349fd0903c270286c446c5a36390ccc0cd2066b0339c0cd00cfe27df04004499a35d91af68666066b0332c0cf84fee19a48e6e086053360bb08c9a4629218a132cc23fb430d017d80ca2a25e43a105d842ef25e04358c26e8295413d04fd42bec08cc428a0c284df2080085d846bb21af10ccc0cd2066581ac40d0c0d3e11a382759471605de426d02fc8102c856e210921c9102d0c5250308b2f824d22c79216e86f846f9a22b81b2c0d9b06dd81b58095088cf11bf04004499a6bec40ec846c505a8227c9aac22ec4646175a08d886b143330ce782ec21f5821a2943e0bbd0c9b4365236691b2c0d9b06eb81ba81c4e04f40657a30bc4ff42ff85e342a9c657c32690ca286164362219986b7c31492f28854c47450c9b4713038acef64557c6d5c176146f009d742f42363854b055c85bd874885af058c8499a35e9336a8cd306998357c471a157212668d320356035780ab8a2720bad0d96404b0c9a4328a24cd19348cba02ae266dd0958175a461619f21aec86bc43330334819960686069f23678499a176119348c524314217a0461e89d7465d01a190bac8cd244e905d84685035d813ac8bee0c5105d849c6a620d0cf88bee462f0c9a50ec88d8d0c2ca02c030d057206b7c7b8546be275a16f41f9a151e12a20bb085de514b08ce8358c10010bb084c802f504ddc40b41269155488ce0553012a1151e2b3e0d5ca1d71abf0baf4c8a01ab918a48ccf035c06168d870dab82c322c2d0848082f102d220708010ccf1aaf14254433233e82ec235bc1aec06c00a268c5282002356d284a8666464f06660d2c8c528200a2ec91b548dab46cb01b300d940dd3070581bb0082084f405e3222c8134c0c2e28190b7b0ff1042e26350d5b518a9425884f058e8499a326935e4861e465d227383ed13638944841085af8116046f410f88f9c14c00a5c1ed20ccc0d0a13ad06660665943686cb0dd786e5037681396287a0bb085e804eba89ad0ccc342a0bb0939119350cd21acd0492507e0bae8200217611aec86bc46bd2199819a40cd3033c0341c1a9c0d520358819e80d0c0d5f04eba27592232097e117503fb8a43c16c4110e09324238281bc6dbc32690c9c065c02a702a6c0a980bae516808b6516f4237d0b1c932327a105d851698177917e404da45a904004499a11c811cc091f0e9305be456b040042ec22ecd166c1001123622c9026e2202808480846456905d845f90136915d41005212c08df46d521b591b2c0d9b06dd836dc093092d6024404108200224cd456a88e6023a0b73848582d985b9c1001126685d844bf050940bbc85d64358a1ac91acc86b442e601998199e0cd2066b034281a560d2f0340833ec0cd409d642ae22519414808164210821184b3c10010bb08d76435e2199819a406b103430177912fc275e126685d8430a031491aec8d77435e235e90ccc0ccf06690334c0d40069606a381a181a66059104eba15710bd4098f0597a2558545434c80ab884ac17350d960366036ec0dc44dce1364090614a505d8464d21ac40d8806515016283711a6485e8066901a184ebc176123b8896a0ccc1b1209e827fa13140a8614750d0a0697835bc1aec09d742ae2314913dc185a0802849a4705a38391c1e8d9606cd81b400db40dbe06cf824c90930890f0244888b0254483445d74121811a425ba15de205a176486da46dd236580da00e0b071301c48249a0c974983831f85e3415c85e342be85e3424c9093084891110a23d8208412691b5486d646cb0366c1b760db70a0a84a88567a1520657c10050934890f0244812a14434104211dc88521b7686e04f06236580da00ae740eb0a3b1eed20b8178d04004673835d808d8a0b5046ba1658117608b710fd8c4f85cf896e82171edd8555214580b601420484f2182823a08466262b05b003071420857d8410830f220590d748ccf199d0dbe46cd836681c1c2019104d9a2182002209c4cbc10011ab68d5f43330334c0d000ceb04b3a2359083c50f614748a3b420b09978685a1a19199e0cd2034b034c904ec100113ac882713a706984699a333c19a606b806bd01858629436586e9c279c50d434ec1ab60b0745958baf84230816844f846c8429841089a604009064225bc0970097204b9812e8156621a90629235d90ccc067c10dd21cd1018c1001436a880e0407839990bac86c51d2c0efb0787938d8200286ad1d5e07c6020201018802c85e50fa085d61f36040042ec286310814097e0260038d81d2c0f0f03c60201c0bb4138d433e2199819be068a069b035181ab60d76027c0313d114c061c0ae202cc9427a2eaa0800a17d472783abc1f6e0fbf020201018200a866606a3035d840608c4f430e15c490bd239980e6885d61fdc2175476303fc9084c199833e485c11cd40eca07d303fd9084c3e6d0b7415b840b424cd155485d8464d284550b780ba7108d22e2c171e0e5f039883afc0ec2078907cf83ee81dcc8e8a509983149189e8602061d830d81ebe8a2a109e03fe914ec214509b1884000bbc8f3243f322f1c110c125f02782137893d417610d628666069b0351840500b2e45e582c182b8444a516fc0c0a0358a80fc0ccc20280597234d82b8417611aec8d7743330333c1a1e06a40358819c01a2c0d47101401661165c900544532847013cc04f842f501779186c057a41870c3b02300b4a9085210011266888e0224210d9087224cd0bb08c9a42e302e3c41e62eaa0e5c842a40488d46433320e983af024cd128c867c467f2199819ac0d7606c7166c86370cbb8d9905d8821f010e820842ebd269a19ea10de249a10fc087608210482092304780a390401443f821dc20844d490d5ca04c466782f2c1a8e2cba16cc66aa14bc839a1f5c960940dd0c9a435201b10cdcc1001126685d844bf813041df60f0f04a322a5c11fc293a40589363250908ef102d0401455522ec90a2804f14278213781376578e1ab6a0a516df0dbb095106ee0379028c852b410050884087b08210933464d2821d0b8c0fee417d0c4f4a5f8b46824d250b455542dec5d743e6d05e42e1c7e5c1cb8416407da03af2020864da1c480e286fae089c11b20da00e0f213d20a019350c9a504fa356d0ccc06a40362052405a342de80aec209f42db2356d0ccc354a1316098e15150a5b0543055c90228d5b85bd0bae85270ea78545055c82670bc6883c0bb28200235d91af68666066b0332c0cec0816445d08d7836504108200a2ec9210484f1440b8306823a02f1a26a480822258585a0f0c820615548a76053983c79181e3bba40c080da15548eea453b0ffe836d236e91b2c06d0071301c48931c2628f3ec50d846bc1be01c3e0714058da493416ec325e1b361b5a08028bb2456b815b01e5687ac47bf22c6d40368df643680dd284450221c73bc4d746bbc8101199e0d4706c5080c01fdc05d8464d2813517960b2e458f817591abe8cd306bd0313d0c380f9b0ca305d642ec2356d1abe8666066981ac41af480e20ccc0d5f43620334c1af459ae0d5c175a0bb08d4646a3a1998199e06b106bb81779186c313e18a48d7a46698357c2eb4294c53541d9086ac10010bb08ad202b50b2e8499a32690a780a7a0ab904004597220ac2cc43898657c1001126684460224059885d7216f0402c87863db70c7e25ef0aaa428a1e808200a1100087810423dd01f790fc0080440f0c7dca19348a5a02ab015603fd613220fa5a45bd14ce053006bb235dd0ccc0ccf034001a900d880d8f06b5035f80ca284004499a17610c380cbb42eb217300c6209464f7a020590c7405b402ef2557015be04c817ad040042ec225f812fe04c0026081df80f100f16078d0201c101605da05bd83c79290a07684fa6024cd1934894642eb22de80f049fa403be27edd09d49fc40328a1b110ccc0cdb0673835d810dc8c52422f0165846b418700c508d76435e2199819a4068006c7819b81976886e45b5811784b3c2aa919348eee4fc42183811140666034601b101b1e116d0328a3bcd0c38051404dd032ed09e08c6b3adf0c9a42970296c09080eee477b2183811141f980328a187018ec7bb20d888d8a43330333c1aec068106938422012ce8a5343bc2117818d6099a039d275bc9a3433b80d200694035f023cc14d48630147d11d022ab0c9a433e233f90ccc0cd606bb03638a48c32691a1486864333033480d8806bc2923093342ec24c883e96916f46bb219980cf80680068381a901b1e1f5b02ef230d83ec21f4c128d05d84f78a15383de80cbb42fc12b08499a176117661f4c04a327bc50c38054e0f7a032ed25608c7605b58137108c2259e0b98175a3de284004499a17610c381ee80314217591aec8d77435e235e90b98066606678334819a6067c034001a901b1e066c034b035a81afc066e0695034cc128c854e065da7bd0102c9f25430a016500bbc8bef168d1f230a429f1f82ec218d80bbc8adf3df5040042ec27c55105e0c76031d01779132c0a6a0f7e855c8f86015710c7405d842ef22b7c17ac9efd451b9f0582ec218e80bbc8adf05eb218c5146c0b7a05b5816d012ce8b46422f02ca810e410620c620a8a42650bd68322032180ab88bd644cb0132854541001117e19ae16970c9a4f740194522de92c10d890628465da35d90ccc363e193486b146b32199819a40d7606c5949182002275d13a6883e043308168a2009d7864d218082a5e1ed349b1a359919a40d8b39211df6461d81870186c0c470e5002eb90b781ec447871ebe8200a126911d408eb0497874a864d219451b168cd206b3044a43fc42aa90bb08c9a432107809178e0bcb02f30521d0ccc0cd7066d81a280bac95c44328a12c01b148d8b43632333c19a40cd3066d01a040d080d5303340353c0d120b6604f3072350a740fb60200a126915549e834475023ac1d8e076607392577c0ea28a2e0f46024bc290a1d2a176486da436e236581b3c0e0b037402f1909bc13c23c0207f60f3f874484dd04f08555228b8f3e42a1827c4100108028aaa472f078f83cd607ca07ad23f383c4205be0f0b83b7d102c897b08e881044896c78f8290a04004200a2aa93c2e08164439010443c1a1e4c43d823b9d1e969d620db4a25ec09bc04f0437321ba11b2c0d9e036501b70082089324465823b811b4844c08311e360f24a753479fc100509349e21020827909344c1a213b170aaa479d21da91376788e08008bb2464da316c3a6685be0f0b8783440b4100108029e17040b210443c1a1e2a479fa3d5936d288cb091619c08200a2aa93c4204104465810981dac84f044bd925f85d921b291b3e928146cb01b400dcc0e0f027822ffc5e341001080408bf05798241c10e6084a45b9a259d0a4c26da08a427ca17648dbb46df21b811b2c0d9b03680387c1c1c071439151dfc0bb11df84efb81e59110e14851da705de4304a1ac50ccc1ada1cee94852ba705d84ef6a73210ccc06b606bb0313d0bc81c8738c51dde0bad0cc6195f0f0642220e768555228ac145c1cf20802921c0ef124164e30413c5285227ea0e008d9b1b9f05d8464d273fc390e11290ee7019450d888d8a43330333c1aec0d4a0627a1790296a557208008401455521761175c95c042de012c00a9c1d02445b01184117e1d1743330332c1b1e0816465da104418d60be702ef22f1c3b4607a1071f83a7c1de407a603c823d3c39ea87a247a583cfc0e788f3a4aeb014e8088812810eb7912d8e64a57583b3e85be2ba70401424d22ec93b141d7e456b815b01ca60eb303e403eb91f760741458da1be11be68d9606cd836ec0dac1d1f09510401455522ec909840986077f81e281e2e078e078fa27790a7475be09348aaa4eb687551129c094f076381d981d9e8751429d075bc09e089ba063b07548373267743744100509348aaa444b0399c0e6c0e6f4390a14e83abc1020436b267e11b3604de28430aaa45d922b38157c0c97470fa36581bb40e0b08bf850c8555274750a741d330ea6074e90fa21cca1ead0aaa47f981ec11d169a260db4a6211138c04f04374216f818ec0d9e0773a3e1d0db8097b0244049885d92326d3a5486100308830982b8e3f3e17648c9b462d057c51ecc8c9644dd81c4520b413c20802849a4d1084a04344c04a842082747c1cf49b6944dd9b5489e8022b846d42aa91ffe07fe0e6ba29ac18ec3e2e0bb086b606bb0313d0bc856520802849a4457012a11b7686de46df236580d980d9b03730376c1b34041044dd8585c4ef467b51aec866629f90c9a46158313d1aec8bae433301b102b80865142a71cf38e43844a43d4410010bb08c2b0627a35d91aee86bc43330333c19a40ccb033e01a001a1e06a406c7834581adc14f6465da1184117e0be704f3020592b26845202f309f2824d26884344c1c87089483fec1f56074849e8023692b8088ae025804a88da68e7f8e299c8f864d219f00d0006a40362019452b8a53da0800893342ec2356d0d5c8d5f4ae521998199e0cd30665819f00d4806b106c7833fc19d60d7a0627a179029dc85de4ac2a22e808bc14a605f381650102c89464236232ed104c540a0c381c9b46ada1998a6e410784b3c3269290e8666067385a252b888651422f02359297c044e29991490390f1c7a430e0326927206bce0b7c3b4e178c924d031f0c978358a1ac91acc86660667833481aec0bae46a501b2019f60d8b0e350c4f8d79a1ac50d648d6643330333c19a40d5b06bb035280d900cfb06c58313d175c9af24499a32690ca285d642e605571128c854e34d705de42fa1c5f845584108499a32690bac95c045d7267b50b28096605a3256501a9499640ca305d8464d22abc271a867c467d233ed19fc866606678334819ac0d760364035981b1c13630797259b10c280c470328a54142ef42c9c36849b650e1324e350cf88cfa433f233f90ccc0ccf0669833581aec0d4a0351036380b2070a60b6250820bb094a20ad617ad8e05a11601f9685b10237236a90dac9a2606cb0366c0d940e0b06f98704d0b787056225213630f390bae4d7a8d5b8200a2ec9210c0b1e42c722f1915cc0aff08211c0907f59bfa824d2326d14fc0a7f02a0839fd37ec07944dff06da509bc6d12185c04ce0278a50a44fdc6fa037ee1d120c7c2f1a0f3093634d7d81ac51acc86b443330334819ac0ce7067d819a8d7c432bd249a063c192f07444dd706f8d3660861c2f5d05d8489486e181fa69bd802ef217d0358606a00352016405a34100108028933424d22aa90bb08bc702f206da5189e84de06bb235e91af684f043330334c19ac06e64665819f01abe067606cb06765175c86ca022f022e8294c05bc04a32205908d889520208850c00950841043bb22bfc12ec6a6a1266849a45552176117649b860d79219980cf806a00352016402b0a8b4a45e38179008bc1b694627a251909bc0d7a44a9013c119a604a8437321ba11abe055206cb03678175c8dda071301c440b780a1e492682fe864bc32691866061c061b04e401266849a455521761193485de45e386da509bc04f04373236580ca28dda036223639143c8666066b0154834968cfe0254211789e8c2ec9178c968e4d008e0b82ec2302c180e05de4358a1ac91acc86660667833481ab60d4a067d81a841b16138d02c81b4f8d2a213c1249a86e646cb0e26864d25240a8fc126919368a7f02a081e511f569a260c42226ec09e0949d0a1905d84d9706bf91eac8c3b0d7886cc026c607944d1306c281cfe84580237216c40f948c0b060385de82ec269e0358c1269193685c805cb01ec118761af10d8683ccd0c10136347e721ac50d648d6643330333c19a40d7606a501a84189e8590061385285117c0e8b422c06c190b620dab459f21b306fdc6898360c0e8b445f0692d0ccc19d929d505d8422c011b90b620fce46058301c3588177a34900fcb4d759af989b1a4beca1b46bdc7af4683846bc30ec35e48666035884d8c3cc469dc2ec41761155e138d433e233e935bc19fa0bb09a260d02069a935ac84ba055784e351cf4867c467d219f91876066606678334c1aec0d1a034485eb509e4497a357e1ac907b3a44a5181406b146b32199819a40d6f06bb0362c29446b02187608be03a4244a5181406b14333035bc1aec0616189f05d84d4e2356d1abe866606698332c0cf806a0035881b1019d60d7a02c806ab518760c4f42f2158582ec232691cf494a60236250c01dac8b870d50a17c80bbc85e42cd705d84d4ca2f1c0bbc8c362b0b1a7c445f0f5e824313198200a2aa917648bc64b472382d1c1c8d9606cd81b981bae06f8070d8387c0dd40e270278a13c109e8124d04cd021480c988b1b42c72167016740c6a42a409fe82ec239e918761a734333035bc1aec0c4f42f20616835001a901b1e059005d72521d168c8a9b02da0cbb8d30a35d90ccc067c035001a90271a05900cec9a2e82ec269601cf48c3b0627a53a90bc8066606b78616825d0692d0ccc17f829d50401464ba4a040e228d9e0374013c509e0899b250b0cdf06738356ccf8417610c100c0b0603817790d6286b246b321ad10ccc0ccf06690335819ce0d5b06a5033ec0d42066a09c68164034549a260d02068b029b60b4a461d8e7a8a8e868a473d41e451876547e195e8c7a192f06d64cfc25af51b3604e028430bb246dda36f933228d9606cd81b981c1c04f14278213388ab412e808bc1a0d46bb219981996067c0a1b05298236452490d888d8b4333033481ab606680a5a050d823641160aebc36ed33228d9604dd91b4861d818a11aec8666035001a900b20528617648daa436b236581b360e0b06e7866fc5e341001339c24ce154c32be0bb08c9a4627a57010bc8059402ef252d917ce0d4a46a5a333c19a60d8a0364852dc328c36581b3c0e260388927b8200224cd1aee8d7a46bda333c19a60cd603380357c0cec08d7446b2104808a889570bad0d76433314ad8a4921b111b1c8666066b0356c19fc659e182c585a099c13c6193486a0035201b100b200651430e0b4a86ab0356ccd7c35dd1af48ccf06698355c1abe0b9a0bad084712cf06cc037605008a5b0628847f8259d16de8a9718ef11290647a1568a49423fc4b3c30e81536283a09348458045701fb01f2e12a20fe20f9a03f523f2927a04b020b6211c21fac8feb03e704f408a0410051b768dbe46cb0366c0dcc0d9a2bc918b945c383b5908d01dc60970097204b9840150ccc0cdb069d810d82c2463253270994e42e6065d032c6196f46bb219980cf8659e1934861a0ae22194509705e0a0bb099630cb2865980bbc8d664669033ec271a2eba0c286216156e2eba199e362a080085d846ada1ab91abc86660667833480d4006b103380351c1a7c059102ef2185018160adb0597a16190824229a0bb099140c9f063ed0ccc067c035001ac4271a059102ef22ebd0c280adb035724d74597432690c3415ca05d7a510c9c6c146028e4100509348aaa4c7506450321a85f2061b84870317284f1482c81b991b9c8dcf4208236580d980d9b0455836ec1ba60e260376037ac318607f107cd01eb9249a13d00467012a1151e0acf428509fa86bb235e90ccc0cd3033e0357c271a2ebe0bb098fb4333019f00d4006b109c6816440bbc8baf430a01ab9199e0d47059722f2c18a48510318d05d846a30356c175e8ab709c6a33ed0cfc8cd20669835980d4405de42c881850165c8bcb18a5040142ec232690b9818c64288030e8272a963a0328a57110c2806c446c521b191534066606678334c19be0d4606bb034680d120c52427902f2c14148b2f426b0229909e08411245918b705d7263101fbe84681ebd05103123049a45552326d08d005b002382158813f4854109e9090712cf0fca42340f5a8200a126915548c9a464da2adc271a867c467f2199819ac0d7606c70313d2f5a8c2702f90194524380cb60278a41640dcc8dce4208236580d9808ab06e9838980dd805004a06229f80a9004f44657a11a03f8c356d2b948666054d8343c0d1804f2141d0aaa456704f410c9295dd1b770c0b18a50fef31010ab709c6a5fd0314410051764977f0b11059a9082085bc03652365d1b348d9603660366c1b5e06da03730375c1bd40dff070b8386c1c3e06f406ff038281b7c06fc0713813c509e09616090e22668099c04d602ff026fc0be40bff030001e1830a08b5705ad011b911be845807cb93d0824d22aa9307618490c13a3e3c308a3eca09348aaa47d383f99249a13d0046d21160115c04fc02c9012a1159e84b616ad05a107f7031180ba41827472781f181f1e0fb707aba1ef927a00c3b054b0236911be845802d922e1c2ff61dba3030845802372236916be13d0453b8392c1d560f9f07ab23ded1f348a96061d97f7824d22aa9193685920bc905f9d0ca4065402a40199027a008da4567a22b80a940554447d812d812d4049605ab01cb81f3617ff1fbf066619e717fa43a821d25187609732fe70f9b0bfba30ec7af45fcd271a97ad4960867c864d25e0d175c8d5b43330343c0d180d8f0279032ed22da0c761ea70c46030c05f450b4217d3453b8392c1eac8f7b428802a582fb417812c8f0c4602e9025bc12e608df476da2e1c2d94493418d4192609348c9b4bd185f2d1c96179f1cb5049a464da17481f3617a40bd8a32d8195e8a7e02a08252c1eac8f9a47cba27f90a200a9b0b5b22d4d0b60044c02e8a1f29170c165744b98edb864d25e502f5a5e0e2720326a0bb08ab709c6a313d0c508cfb42f2033481acc177a2f105e6609348c9b475583ae9195e93d00b5b22369173e08ae09510c9a4328a5e111b1c95c1271b0c9a4ae40d768499a32690b8c0b8f07cf83f5d175493d00b15a113046d4326d196c0c3a07ab0caf864d219450d88866606ad8bae8200a126915548bb2464da2e2c0b9205ca05cb032b80e60076003c403e780fb80ff702530329c195616f24373237391b9e86e84b3ca36580d980d9b06cf0309c0d940db206e9837680de40def037f01c041c340e1e036901bb00e1c0700070301c440820841104558266c08dc88da45ab825bc159c0abe02b1025ec13f48ee7427a25c442d2696ff45df02f1c2d6485ee05ef016c00b780649420e23f3911dc171f0b97a30cc16ac85ba0b01040042ec2313d0c4c855a0603817790d6286b443330335819e6066a0248a2499083c205a080085d846bb21af10ccc0cd2066581ac41a7c081642ef2216c180e057816170bb242e9030b80b3805b10b472107109bc0a1e45fd02fec192e86494635217110a420b77452b091685d9231180ba4169342d922ef82d6485ee0310817040c928a1e44dd06418200a2ec909e284f04b0b04871133604d604df817f80c000bff03d8210411f0e8510054b01b291b2e8d9a46cb01b301b360dd7070f837f80dd40b56027a01fc50b580c3b0b64a11600fd896880627a35d90ccc0d0f0346164885552236912de0ace02b10325d13fc85bc06138313d1af48cd32689040146d521b591b2c0d9b03650373caf242ec92d26169f42ff04f08200a2aa917648bbe02670416409e2841046e7a1ba12cf288ab06cd836780bdc06d6038882369159c193208028bb24b4725a4c09e284f044cd8180008208b5646cba1b306ff431181b9c9679436601c3030c42ec924380bc64278a46c8705c356c2eb41761184e06140b3c813c509e09616090e21358137e07b042f903e1d0a200a962ca104014373237391b9e8d9603660366c0d9406ec036b010411156099b2beb0c9a4a480c4f8200a2ec919369622020821b291b2c06e6070d8387c09e284f0490e22668099c0bff0940a32590ca831aa0bb096304b1d0591d0ccc1640430a01779272a06b246b32333c19a40d1a0344013c8505c32691a1e068c0362013c80ca28c3a14170d4606ad835d8165e8bae45830c52864d216450b2806a043512199819a60d760363050f0627c17592c568d5b42c8a1998350417611ab686ae43330333c0d620d4702ef218502cc41269193688ab04cd813c51b9c96134366029f80a8206ec13f509f60a1904f142782137890e410050dcc8dcf46cb0366c0d940dbb036b15f482cc24d7435743eb908881d060d948d9a46cfa36581b3606d0070f8389c1c1e0bb2464da4a05249a063e063d01931178c8c66195f15e11555041049e8022ac46d4100517648c9b462d0316c1e9e8c96470fa1c451b2c0d9e036501ba027361042082084d0178d050042b108da87392111075b4365870fc2aa91e960f3f03b523d3cae5c4f4046d42aa90a280a2b1e7515cd076fa22183a142aa914e60a6b0ed9088a02220e7384bd9273864d2356d0ccc521a2ab615ab422f15c08499a32690b98511219ac33fa126685d842eb21730128c867c467d233ed0ccc0ccf066901ad81aec0d4a06b30313d225205e402ca018250be82d1a155485d8464d21d19145c04440ab7017590b98065145d7256050bc805940ac2a19980d6c1594454d815300f6287c4453595018ac6017610bbc860943592321c199e06c8197705d842fa02f9c2ab88cbb46a5a334c364c17610d4806b10a5a8b468499a2aa9189e8d764333019f00d620d8f04a3244a408c2096603ff21ec51976853a0a80831d83e2426ec208417610d888d8a46c5a1998199e0cd206bb035281acc0c4f42f2017790be8155c0bad06cc0dd9055805558a5282ca0b4682002100512668aaa42ec2326918760c36030e0311c0b4407b142eb214500b98065143622362d1b1c86660669033581a8c066806b3033f8225205de44a321ff9179608bf022f014e8165e881643a32113008220452022201e992a3014a0082105d846038302c0bbc86b1435921998199e0d5b06bb035282a44861c2a110c4f42eb21650175c8582168d0400445d05298102c843008d90aaa43652365d1b2c06cc06eb8376c13fc8aba0a1d0d5b46afa199819a60d7a29d5048412cf0666290f05d8464d2302c9c8c2f9c65dc21cd080421ca1556256a155489ba054f813c1293a286a1934867c034001a900d8806514499a2eb90bac8b4b42e6025190a9c0b6a12cf05d842f2017790be82d2e0d4006a4035881640a5b4356d1abe8666066981a800d4806b106bd01640296c861c290f040042ec2301c181605de4358a1ad10ccc0cd60673819a811ac88d74209010b040b4100119348cdb06738235d0870883f02eb22ca80ca28b4746c52333c6a54520c6bb41b111b16866606690339c0cd0143011af054e1977149c0bb105f40bbd09334a49236390bac8cd604ab833f84a341001199606a00352020590b20083f168f04004499a22e808bc503a2920326a18762d2a13760a1b4278246c86ed41691189e85f402f205de8673a19d90ccc0cd60362035ec19348628430e0651824d22aa9097804ae1265093345d7a12a8493414383d8c32690d8819460b7c2eba28c211b20ccc1a920802849a437c21be91b2c0d9e0365036ec0db8117108210401424d217480d940dbb06e301c10082084a8421402bf815f605d012dd0ccb4334219a90ccc0cd2066b035d81b1606b427030b7b0ffd083b11ad0400466581b10102c9381441d943b861d0cbb8200a2b9810640b1e449921be91b3c1b720df0912a082105d8429a01700191e8bce0c2d0d5b46afa199819a606b10362035e8a15425190ca28cfe466b0d8e8959040084a32404c6b34104840b430e8328c23591af68cd60ced0cd606c7065182002215c10be205a22e010421bf4918027a10400442f0215840b425d8097812a21974157222524e060dd886cc1b9d05f405f38b7286ada19980d62136328110dcf09e10aaa45c3825ec21604e921ab68d5f43330334c0d6206c406bd1381847b8932825a04988200a13c509e0899e04df041084a32226840b44e74555410050882087a082105d846af2357d19a40cd30343035e813ac89d74629218a117dc05e80bbd067627df04004499a1ac51acc86b443330334819ac0ce7067d819a811ae846c444d822789aac10010bb08ccb035881b10270286bc466901a1813ae89d644c581318102c84da0bbd136327030c2a09f509464477892682df092682082119815f62d4e102c848102df049284a90946824d24f0455541269155493bf423302bec16a686fe46ff236580d980daa036f040f112ee097a09510401424d22aa9275c103c44bb825e8263804a846dda36f91b2c0d9b06fd036680b3c8ae60821040146d5236ad1b2c06cc0365037ec08208ae6022b059e8200a4258218a104208028aaa44190106813fe856109fd099b09e30aef161711dd16170c524314230a80bb08c9a461b830e80bbc865146b3233486c5c24cd09700972128d067c467da33f90ccc0cd2066b035d81acc0d8e02ec2326918a486284615017790c34194616f42ebe0ccc0d0a13af042421090a8604c504dc82ae4257c254434bd1a648666066901ac40d0c136313a706661a5f0d164667867483330333c1a1e0d1604f309ef82ec2181096bc2aa909e289df428a04e686678d4786ada1ab90ccc0ccf03500351c0b221662128c88b7102d128f0d630d5b49470d5f84a385ce891684fa89a38aaa86690d5e84e9a20f84ebc2aa90a2c0a2e09a90a8f13fd0aaa451704f186af8bae833301a30507c2c791b2c1be20802849a45d92326d18b40c5b031703ffd1eee8f8a49990126125ca24ca08028aaa436d236d91b748d96036601b400d9406f10389010410c94847c056305248924909e8665a19a90ccc0cd606bb01ad08b7c1005206c126a1996205a09308853436d236586d3410051764909b446fa36580dac8e0b06cd82f191b6e0df305ed01261085016321936924d03262325d18cc0c7b195f040042ec226cc136405de440b21ad119ac19aa1b360e27249b0bb246cfa4b880da00e0f178d040042ec220591996866a43330335819b60d0a035a021b80bbc84c613af090e047b811f081a4326d0d948d9a4940a36581b360c7b070f8389c195e8c660c9906060bbd049a424c224c9121c08f6095106da0931122d1a17049a464da125008f808f60519012a114ae896e465f064084eb24a7c4e9c293d2356323a0ccc35da0b62045808e105b0023408df8200225cc0ab88d2f46992199819a40ccb03430275910b40431102d12a804e9a34290d0c8666066901ac40d7845be0800929e08b7a1ac50d688666066b034280cd44a5e104e205a08008d76435e2199819a40ccb034302059104e275a17648c4605e32307d1c168d961c2d06661ab70666066981ac41af445be199e346a0da0367e133e099e05e321380208434cd18a48cd31af506ca46cd236581b360e1f07138493464bc10051764927345e32213c1c1691840931040145d92497c170e04f148e802f1909a005f0020821b291b348d9606cd8387c1c4e124d0c990410445504a8845589fa85c391d185f50a0b842d810c840b417611a5e869843330333c0d620670068b01779114e0c2a13e70cd31a6704a84467118c85552326d0cc80cc7195f10311c1d0bb245e3247f8922436586d54126915548bb245e3248710e0c8e0e446581b301b3608da46ed836f8115c09f62311049a45552285c119c0acf42542246812bc125a199e345a2366104209348aaa46d5236ad1b2c06cc06dd81bb009508a8f13f505d8469301ac4149e8c720bbd040145d92266c099c041045e32367d0da0383e0802849a46230174813b686e646e72373d1b2c06cc06cd81b281b4c0dbb06ed01b480dc406d60380047cc082088cb23f90daa46cb0e0b846d2237d23c688ae022c012a10b64848602d308538200a126915548c4602e9022ac224c88da4238220d808d008ce02d9212a1166e0a8f12bf049a455522369143c88ae02a904a886690d3e82ef21998358c333c348c1001102c84364665a199866dc27bd09f08c2b114f118223890401424d2382d1c1c8e0f46cb0366c0da00daa036d036f81b3e46e20802849a43732373d0dd08d9606cd836780d940dbb036b01b70082084984499220c88cec1b9827841b291b2c1b9a09f08c52468b2333c6bbc34990ccc1a421a4c86660d810401424d2382d1c1c8e0f46cb0366c0da00daa036d036f81b3e448211ec446e08028bb2436d236d91b6e8d9603660366c0d940dbb070581b480dac041045e322f688934126915548dbb06ed012a10aa4143212648e0b46cb06da86cb0dda8373241d91b2c36ee09bc2f1a093489bb0465813c111b4915544570382d1c1c8d9606cd81b681b7c0498424304a8889885d8861b05de8288030ec505c10051b5486d64818236581b3606ca0705836dc1b9e1155024c224c909e0841a0427841082ef22f38313445482ec41b984edc18e02ef413805e342ec918360c17178d05864585a2b7815dc177a080085d842c322c2d227c05f6040b22b782ef417610bbc8beb0647232290a6418ca16be40f20b202d1e0bb08ccb43352199819ac0d3b06bb01ad0161686284629217d8179e177a0c508c52461b018502ef41041137613c21b548d960d9505d84603030282ef412691156041c446d223d8119c12a2093089324208223d8115604a8425a08da8499a32690b8c175a080085d844430221c203685120867043c8102c8ccb4334219a90ccc0cd2066b034181a140d3b06bb033ec0d6810d1486a82d6c0c1006284629243e1179e0b7a0b0d05d842ef22fb809d489d6429804cc820021761110c0887080da4338102c8ccb4334219a90ccc0cd2066b034d81a760d76067d81ad021a28b5b0304018a118a490880615043540bbc85f602b890848499a3269193e0650128d093343f301f244a3410010bb08ad2056981f180fac900548422199869dc10052174093246dba1b711b360d9e036b01be808e08833163d04014419020d808e090a0163d049a42382237d115e08ca095104014852812611b6e86dc46cd836780dac06fa046fa21382c74100510960428046fa16390dac8d9b1be70bb24306018285e3410051b5406da046fa212c24c41b291b348d9606cd836a80db40dbe024c224c909348470446fa12b8096812a216b40c2b18a505b102b90b1e85ad81820585410051764906846cb01b281b760e0b0208241d809e28c1a060b0bc68200a12691b9e86e846cd836780dac06dc024c224c910960486046d212b8254410050db406e6024c213c513b68c1604278416420841220137c049844eda1b711b3c1ba2176486ca46cfa36580da006e60707813c518342f1a080286ca06e983768082089e702708232c2864115808f8093245d921b691b6c8d9603660382c0da40bc642ba041c8200a126911be847042330233c08ac08af0208212a11b348d9b1b7d0bb246d521b591b2c0d9b07058373c09e289db42fe0306c5e342ec9193686100613027ec3d34100509348449022502368717c100112668f27079503cc8102c894643342334867dc2ec90d9486ce46cfa36581b3c06d003780377c1c1e0a3305e3217b0523c100112668ccb033e020591f6e251a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19665 23760 == neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19665 23760 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b47 : f 47 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 94, 97, 106, 113, 124, 128, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 94/2=47 by decide, show 94%2=0 by decide] at ek; simp [b47] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b47 : CertH5.Sinz.extAssign p w 47 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (46, true, false) (by decide)).mp ⟨i, (coord (q i) 46 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b106
