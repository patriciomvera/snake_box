import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 1187857) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613))) (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119309428007061))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 14698143899) (leaf 14698111123))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125907840311429)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 57730333745221) (leaf 57729259970569))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 119311039013063))) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121510062301381))) (.fork (leaf 130306155323589) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 61029271330891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330887)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 131405666967751) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 65427317907479) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804250415303) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))) (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 53332689936415))) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007398866557538582686) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018385) (.fork (leaf 53332690018337) (leaf 53332555800657))) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511255) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 140204310323415) (leaf 151729562424653919393988822))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 66528440295481) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956185305))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 16980599027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 16846315739)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4325663))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4309359)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4276599)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4522391))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506031) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407767)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3e703c381cfc0fb603fb169e0b54e8a1a0559167b5aeba076003fd166847e5d6a7d16b605ae05af81d781fd40fd66cd58fdfaa3f15d740f0c5a90473f83af80ec00fb703fd03f2d22128ee66ae981af9a6ba3cbe0938da8b425081ca90b815346b4f65a8843e35a7cad3ea1d501f4c0eda43e4b574c0f24acc84297033c80d52683ea9c01dcaa9c01dba1d5607602a7007498200a24e9123e5a3a423a023bc08f0094b039403a5c1d56075803b003b2cb3da055247f5825e8b4a28b5a02d702d781d6e875a444592ef914dc0b8a024c21ba11bac8dd746d7836dc1b740e2f039201c301c8ec5d60aa4d3532d1f83b3914dc5a442d2301d69b48e84e6aa6759f21d370b8a2a92561882170222c1114075a55860e9b864f12ef9aa42888b02e0875aacfb12ef9085c5a30450b0285c0a180a1a055902abea1c41e18b3f25a1f473781f181f6e07dc03f13688916b605ae05af83ec9b3563ebea6a654b142e09f61ad0601ff01f540ffa03b303a38b4225353291ea16f81116088a16a28a5a879b42d6c0b5c0b5f07f3b66ac7ef42368adfc088b0445119f88838441f21ff12ef41e54d95c0615967e916b40b5b02d701f91b2aa3f1ea6a6c18a1f7e0fff4445c68882a92327814dc0feeb3e359a7a1270552446d025e81fd567b215655826ac6659d92cd4a2d78b3ca8ab203fa560983c301f68b3ba0e9a039701e481e5e5353aacd07f4039f03fac1f374ac6178e8feb027302868ae36896f025c02ab80ab0247b2ce422f581cde07c607db94d3116bd4d4e08008bc76cd7966f512fc097f072b81d281df604e850d31387acddb66b439d566c516b40b5b02d702d78177c07c907e3a1f91ad8f5aa2a696d9ac0f930f0f07e5a2d7816fd02c60b3c05b1b34d23d62a810f2a82df552482c9165550a50055803fa59a0aae98f2f87cd81f680e7c07f603c303facb2b8598a448f814b887ced99307ffd35c82f2232d9b316d769463d031ec0f34861c2f0758acb08959656cc09660987ce857e2b19b58e90c381e6aaebb499e1fd6052a0296155950afc5976077583b5daade9d8b512726e782a921791196c897a0445958cd17140c7b031f04cfd1f148917247ab2361156e0daf07050a4e87f592ef90ecc0fff03bb210b8a6b8888b153987e9864f0297814be4bbe6cab215fa1ff48f5a933d5c10b1704bbe4217163150afc044604458762d10f60dae436c236cd1b5e0db2036d01b841bf40dfe06ed837dc2780590a2c86b64e41dcc072a03b75906824e21969170c592d42e4017241cfe0ebe078783edc1fe64c871e5f040043ed16411081207440200212710aa48feb2c822112408940896039735dc418564b3d24eb0275909d484c404d5963780aa48feb04f30397d9e3a0731446b8a9d5ac54283e0ff807e207475906877d83b691f548b86a04f590442e0561f820022f1d0cb4d8ee42f5018e818ec0ec707ff23ccd1dd48ca7461581b411b4c8da74679019f019f60678034d0347d353415491fd658cd2c6483b3c4a768776461592cf493ac09d6427521310135658da42888117048e0584b4543220a82a923fac13cc076a42630262cafa81305076b21db1143e08d7054d0a0f8200220580ecccb2472e9259f43c313fdcac2a3fbe0fb458c0444501fd8aeba3f2a0fec441f220e01e18b1720f3661ff0f2a95398fca864f15d5caec6857e039f162c51fdd5da60fec07da03c31610cb098840142a921791196c8c6607f5831e818f6063e05ed017b8197e066203cd214d80a24061c02230dcc454b4112f61c61490c867c0b6a0370a1b8909e089df4657236bc1b640aba055f8372c1bd406fe070501c401c5c071e06e501bd01bf60704070f81c581c765872422e056d508d2085a04dd02c5d13ce06321b0c09f78200a24e918cc0bb307f5827980c545863020936151107c045a052722ced26aa246e0802893a463302ecc1fd6081b023482168137409aa43190147916ae848044a30bb28200a1049275e89cb441f0e3f80a128b4e162f55d31e5d0feb02210762d10f60dae46d781b85ba3c967eab7c154909cc58184563815800a220a1f2bcf160680ee48ebb2c17a16f89fee4b08467b81a701a7c0f466bac07aeab2e23fac085c1d8b46d721b711b5e0dba039081c680b80581d2c0f89b9c211a503eaf4d05e4543c0cb687f58307c4bb2967a0938d8140cb5049c432d2dcc4b01e85c802e483af81dcc85c0990f579c2bcf03fb81fd6556f4217011083b16887b06d721b611b6686dc46d7836c80db40dba03708379c1bf40e0e071b037ac1bfc071c0727839280e341267084695ec10b7c058602c415f39aed80feb04f301dc91d764ff72584233dc0d24069c069f035580d7c0d9707a321549196c8feb267c013c89a0a0f7243d725e56be9426b8135e4bda15340aca4284a1511b87c3facaf8209e603b923aec9fee0f4643e0b33a00aa48feb03d725e56bd9415490bc88cb647f58117055008a86122e091c01594a1d942f82271c19d40ce7183d2a756b15358587f589b9ca07c0ebb15400a1304b3c57a603b62e12076bd2c2119ee069c069f15e81aac83dca1e74b8510f390eda42e0502782a9229a814cc578743aa03e98341e8eda43de21ed1a04e86a946ab216f819e40cf72b11a1b001a66042e09b4283987f703fac1d76379449b435dfd0b7c577da1810feb2b11a11083b16887b06d7236bc0dc20de706fd0aa000f828f4668100f7282a921444143e0e5f678e8731822e083c171832f160aa48561025e025d8aade84426e1907f62bae83f2c1dbe87c903c1575c85af547faa7022d780fac556587cf5564aabb0552448f825e814dc07f6039f01791196cd7162b8e2222c17145633463d031ec0ec8078c07d303efc616a56292b9f2307c0c38573a0f3504016b21a2c6915be7bca0aa48feb2b9521b851b8c8daf036d01bb00dd40722134208f90195e8f8a47bb22b1dc5c522a89b6e48ab03d3232bd0f6487214723b22941b5e0dba07c521bb01bae9a12ae3087862ab2b54d43eb41e181f37423a0938865a42e4017241d7c0f0f07db81fe8ac660fcb45af01785494a211b28c7a3cbd0b7c088aaa49096e04b7812e012e40aae03fa56fdab7e53b187cdd6fb8445cbbe82a922f1d0cb48feb2b54216f8ada285e902f5031cc0c740c76031e01d101d8e0eea486221a410d248cf2067b835280da00cf6065383ff9362e0b8a07e7a2d7854cc0f33524d0144856881b5b152d10e3009e0aa5c0262028bc3dd41001acb68c9e2b63a1024081422a6039d22d78a19b424e0aa48feb2b55229b8171456b52b1b292180e94078c03c123bb916bc051215a206d6c452a23b90ef10400424e22f1d48f656ac44bf025fc0e9433f809d1535345af1b88aa3f22d7912755a90acb68c9e039f567785e3a19690bd205ea0639818e818ec063c03a203b1c1dd490c4434821a4919e40cf7034c035280d6006d0067b15a281ffccbbe4653230ad24d41549193c0a6e2b1983f3d16bc5681523d82df9e7e415491fd60f33524d0144856882de80dad824dd485a7c460800849c42a922f1dacc6897e04bf81d280f180ecf4251229b80d20d633067901a080d300d3b2b19291ec27454d4d16bc0fca43b92154911160a6e07f7556f824e32ef9085c564a4445822288838441f025121a4119e4069815dc94d4d16bc0bbe222987e9aa3f23b3c0e54077643a401db8177d221e0aa485e4465b229b811165633458da31e818f758a6a9e625492933a8f06ab7d4d4d16bc07d687cf088baadf055247f581e3046800eee524301de10a24bc9a153c4c860aa4870c619f236dc158e0e46195f055247f593f6d0ac13f821f6c0fee2b0d12ef9111709b6193c077242a92222c14dd54a208008b86259212cf493ac092a424a213a913ac8418021312c5040d410050aa485e4450b0285c0a180a1a02aa01558155e55e344bd81308130c0987072d81d301dfc078a0777a1de91de4d1fc2af683c1916bc54764535c03182a9215f8088c09da42b0829aca6c454db45ad816b9fb441d781f36078603ed039f80aa4d5ca439c01d001d14072e4398a397daba6441c429b55d287f5d49987f581ce988388b5e2a32a98f458c4088aa0f955c84217543882a932ef9193c55c3429b0f2e82f2232d9ab5a8bdf063d8331c0ec8079a43d3356cc0fd08b5e290e353800b7c54f031a954da430e016f8a4388b5b02d72f628200a15490bc88feb2ac0a15a40ad40eaf07dd81e511e7ed58342bf01870a3f007d842d714871a9c005be076f2e60534fa897a070b21c311c34d25c46d7836dc1b740d4a4392037581c8c06fa06790499c126c89df43530e60065943eb916bd53861fd65578475f81e61aa44d0792a81216f816bd48721fd6556f2ab623a691d66874e56310f7bc16bd51961fd6057e283ccfe2879723facaa44d08242df02d7aa8642d7aa86c286aab15551c09e53416aac0d55e0e7555364759a2d7a95ec127196108cf70349034f81aac0d9706d5815049baa854a02512174018940cd65513b3419877886c04263033c81b36321a0a7c338765db831289a0c86ca46cb2365d19e4067a067b819e01a6c06a2034f0352c1a6731d2aa583f2a16bc0b7ea8cf0474039403a5c0eb00e9b43ad2286816bc2a736a33a1601bbec15f81fd6075e07f54fe2827301d780f9d5482a43948f61fd64bbe464f141e4aa048b5e2a3fa1fd01f360feb03c3154491cde535ba963055242891542d0e800ebf05bf148721fb43fac87f8073e07f594ac5142e050c2a7b9007290e415491fd607e6281a83f2c0f9207d6028910f9d142e050ca1050feb283c82df80fcd420a0aa4853605370769aa7623b2c0f34d4da52ad54ea073f54e6849d23fac129653641d370f2e47f5941e416fc25c2a1050b7ea439091f2a6e81f3aa6e41f3aa3fc17001e1d53460aa485e4465b231ec0e8c044625df214d80c3863520e7c0400424e352ad09cc0a1a07db152c4a97288eb047701d210a5c3ae8468d21a3919e40cf706bb01b001b1c06be06cb84da19a6c3faca462cb9b064f039581dd607490773d0c287f5839c81d5c075803ee03efe865c3faca9448acb073903ab80eb007dc07df94278793c3faca92ed21c423a01ca41d5e0764074d23acd088c5079977d0fb62a40a39f80800849c42a923faca904d483423a023a811d60ebf03b201d2186188528029b12cc996481d9a0ebd491e1d35460a1cec0eb3a39d057ea8ed0972055901ca81dbc0ecf076d03b980ed14d4ea8c80b7e2a33951aca8ca0769479383bb81d34072e03c951a584bd81cb01dfc0781a87f07da03c350cd82735460878783edc494a53631dcd0552428902df81f36040042a923faca88284090205011200e50073803a003a288838d18f6849a14d8183e0a17028602abc0e628e5f531e8b188a886842ea83b0feb114e507b83c301f68a31ed09343088309c155e521c51688748a9c2a15f816bc54282a0ea25ec0e580e96077f01e040f120f1a0777b4871111405c20ed10a6f073583aa80efc0f8f07cf83e9c1e4cd21c44450170876dd4e4d10f40441044515010a82a87e007fb53fbaa0622b2c0e700eaf03c003e381f740ede42e1519aa9fda2e3c0e800ebf03c403e780fb853f11dcf04480394839680e6c0e7203a083a2c1cac85c2a43953ce29f8211d00e500e97075581d600ec00eca03a4a170a8cc4100508248dae46d9a1b711b5e06da06dd01b841bb6071a09e014f150b7c53a805e3a1969a7b485e9063b031dc0e894e760cb4d3b7464f032e87dcc040047f581e18a13c88171d74293fa8c7c31cc1d14076403c603e981f7e07fa0775a170a8cbc2f1d0cb4d3b0234e14ec4a76e863a063b032f80e880ec707ff23ba9567c329e1fd6441c220f91a108cfc0786a13d0ff38847055247f5814d836b612a2432302df8a7488f0f07db83fcc494b463e1f36073e05e3a1969a72c85e9063b83b1c1dd487b147a5acce1370424700fe50feb03c303aee846c3fac0f280f27077701e681d34072e0797839781e660e9b03cc01e4816fd432654242edb03ca03c9c1ddc0eef079303a680e5c0f2f079523c7d1e3c8e5e074d81e600f24254944458762d1b5c8db346d781b680dc20ddb09e001700a3308b5b02d701e5948e03cae5bd066760b85463e0aa48536053581e39170c1da219eeb3aea5623cdaa6ac07e265df21704111c1f5a16fc07d64447507984b7025bc097009720557015600fb54d2ea57e1f5a12748552465b34af109cc532d2988229dc14f40eaa09c3a1a410d24cf420679033dc0f3c86ca03610144426d014621c9385dc55bca0f9a47cba31580f5488d752b7093a42a9232d9172e0b9b075f84e1d0d20869267a1033c819ee07a4436501b080a2213680a310e49c18e4ade503f821fb10c420f5f42d8811700b38a14448e152fb43a301d901d960eeb49c3a1a410d248cf2067b81a600d940cf6036104da0724e0c72567b210b8427e52cc977d0401449d21549a5961387434821a499e840cf2067b81a600d940cf6036104da028c439270bb8a31c95bca0c5603108b3d9085c213f07f594b450898089a044d839d90e648e7b439821438258886e14371236bc1b6406fe06fd94d1a5df2f688a5980edf51274fca8dc42d44823a01ca40ec40748696212ef91117105e0aa48c9e053714af90afc088b9fbb0eb345bf50cd82a934ac108e80729075503afc0ec40764074d21d2114d643d187cf1387434821a4919e40cf7036501b080f9c529d43a101d841fe40ff70773a1e6111144bbe683c949743f341549a4ba526751eb14a3c977c8746073b23a3d1cbc911902890b7942708e7ae0802893a42a92327814dc527f293c223bc08f00ec6074da1d690930861c028902e2934fc1d180f3487e8430e02e284782c1a05fb90e7e293621648724ec1a0060f90f9d1714526d479930c003f8d30da7f143faca4d28b8a87f12d44683cc3e782a9239580e920eeb03ba01da51dbea53b2615214da5df42dfa849c3eb94550061c1cc0a906d1c2c870c470d236bc1b6e0dba0392037581c8c06fa0933824dd196693464479831f92e1c3ed81fd40fee07f5d09e8390a1c891b5e06da06d701bb218a548ed8b283eaea46284e62849948d51cecd22aa43d4bbe691501d681f5d464672b80e8f07ff83b380ffc0ffa07e350c9844714880a442d09507ff83b380ffc0ffa07e3509e876f518e8747b425472b52ef98b283a3e080285e4450b0285c0a180a1a050d815500aac0aaf28fda1308130c0987072d81d301dfe078a03bd23bbd1de4d1fc290126399111451a50ed10552427722769183e05362822078e9d478552a8c2146901f6d47da16cc2605162f093a42a9232d91cfc51d6453b029e80eac07d103ea03c991db6879e43d5346940f94d1e4429b51e3a8f111fb07d5c1005193c061c0c262b1b03690846806f7a36bc1b5c041242661281a5df34609a31cd1a528e721549a31c8536a39b075aa323061c07f703fa80ebc05e4465b331cd187c062007a521ec12946182707c3a4f0087fad1b807ed22d98258cc38c5eaf040067dda35e90d7c8cf2067b819e00d4406a60347076790828081a42100ed4d2b6a0a26496211efc3f8ca8428c7c10b8a314519a28cc239791cac8446162d239d918d5463e0f28d0c82a45518268c72b16918d4518f0a83811181f9c07e8a26d057e82070eeb03a481dd01dcf427a1e4c8edb42230b1690f948c6a8207091f2864517e83cd03cc81d360798a193040142a928f58a2ea841003a3039d91cbc897a73d7055268989457d14dc516228b3945a8a270879a43f42187286ac3eec0f28d1631f5d093a44a583a6d0eb4861ca21d075603e401f528aed2ef9a0883eae0802893a42a921791196c8c66064f029b8a2708a76053d01f440cc207ca479321e790f548b8a030e025e85ce41b484c262b1b08448093746f7a1be108d00daf06d9063911b5c0e3b02f6010490c524e46a26a0fce03f350cb87f514439a196861c1e650c1f289703faa8874100512748552465b229d814f4075603e401f440fa807ca479321e790f548a6b04bd108903690a29d06f7a3e5d1b5e458a06d703ead30988b8a0234024dd0824841c041d98e08200a15490bc8cbbe464f029b8a1aa50e242b4815a81d640fbe03ca23eb945500f574e5c2163112f42955470b2385d0e188e1a46d781b681b6e0dba0392037181bac0e46037d0499c2588093644efa32c91f66848204d581918174e48a814950401449d21549a1ac88ef023c03b181d36875a44bd02e285bd012621fd7432e0bc88cb645ef831ec1d96079a43f422e28c6a415f80c2d040ea13c07da2863215f8496f040e938a50c3464f395ca851342d41f94855267f1214a00ac0056102b102ad815760a6a05370299a81a410b81e5ca98149b432e6c183e06c0436128f1d19e40cf70354835e80d240bc651270b5154b3c852858e14bbc479b21fa511172e7209cc508d284912ef10fb45093284b0111a212c53f114be41ef5fab057e87ed0552429b142390afd2f3e0fb50f9e0aa48a16050b81430155e504c429b141d8a0f25080283681e81a0fc1eb21e7c8f56531e8b18854463e8b283c503d82bf4c73849d2fe682a9410b8a0dea4a8562d2111818d4334b0fad506c42bf092de058c53f14b3e055243d021eb148e8a63d1631036b90db08db346db21b711b5e0db2036d036dc1b740def06fd038381c160e4a070301c6824ce1b5b15498145087fa222968200f7ea5de210b8a08a504604450111a332d410e8224111a34c5222a445c30a818d42c5a29f90482054d220b8cfa92a2863302ecc11cc88df4c14022cc16ce98de7bf14c730f050772424e21969a04e501a42e4017241cfe0ebe07db83fcc1e5e8a1a990f0e6a03aa01f180fa40792450d13c28d07c1b010d848cf2067b834ec0d38e0b20fb44fff450d82d7ca00a5011476383ccd086cacce0800849c563da23a811d60807024f03a6975d09df767d102e7a7e341cb972748734421b034391216503e1e5c8a1a03fb03aec0e7c4b9b45ad8dcf10c241368436021b051b0c8d874679019e80cf80cfb068d0357c1aee06ba067d12c1c15e605b40a130c980865424aa0fe84fdd1e5d433e152d098e141d428680fec4f2227d681e189f90897207cd8e5c40e7c07da27e723aec270eacf0724f4fca56a221d395ce43ada0ed4ae360ee10f9b075dcfbd83a4210d84b1a8d1b4347219e819ee0d0606872fc7839f01f6a7dd417009c453e680ee48b8a1c54a4da10d808cf206bd13ec05aa43f5a2fd80f4654440fdf83c313d009f32897227d1a39a80ea807c60d07a4dbd66443aee7ce434690d1c8cf2067b81b001b2e4f2e0e7c07da19ae2fd587cd81f689e844f4827c013e410e90a2a427b1cf67a7c4889389f16872a67b18e6689c393cc2141c14f813144f84112713df83b94100109388449044b09ea869db3d1834f415499eb44283460f84da10d8086c246c3233c819ee067c069d81a700d48382c05138c9553e6488f3063f06c48126e856447e90400424e223a808ece5e248aea6e70846a38bd0e328daf036d01ba01bb691660800849c44b702ab8270e88ea023b0c9540ea2a42d5373842351c5e871946d781b680dd00ddb9e4b0d4a46a5a33c80cf406c006cb13cb83492b3bc9c2415600a5c052a029613ca09e584f352798a1ef11db4aeca0f6922a6039521cd14de4399a71528c1f03b922e2848ae3dca0e908751475328a9137941db91ed6aeca1ef7074843a8a8a925a042d6816b605ae05af81cfa78653c650d808cf2069db25189b413c4d154c0c4a04f72466e68342f1d945a0bd765a121a790cf406aa63434d4f07cdcf048354a355919e40cf7036004da258453a289dc4055247eb21eb91fbe8f46450f898e0867c08d7022e09fbc54b004715b988a1c00dc286e246e3a36bc1b640db706e581bc40e200e2e0392039380de80e1f039301c2024cf3a8e13f60fdf47eb23d1912748552465b2144408b82638152d10cf8549037310897aa1c013ce06e143712371d1b5e0db206db8372c0de207060388038b80e480e4e037a037ec1c3e0708093393ac90ab40a8a054582a18094c8cca5bdda2358175e04b642460df4d0854100512748552465b22b295bc8b8c75bb4225187182099f02a8a104919d40ceb97310552465b33a5d0ab40a9f054d0e31d1994b7bb42e8819100c50336e12748552465b22b2915140a8b0543012991994b7bb45d7818c0192e19da09e84dde26f99386d0a5c0ebb020021549178e85e4465b3399912fc097f026003c1d1e148ef3446b8287c4c70433e273822a389c2c4e63225f4e690274231ac0a820ab344f5a4914355434c90cf4069e58c30fd647efa1f6a72752e99713686e143712371d0c600c5f06d7836c81b6e05f04392040fd1c3e0708056f0332908b40b1764fb82d3859bd39109c8c136802a082acd1aac8cf702e04b088360233c9c67c1271151c0aa62716231ac26d086c043612361d19e40cf7067d81a081a340d3b034e033e809e4142604f5a27b9131608ae44a793c782a921eb9143e08d7131c10cf89c2c05c01c4db2c2119ee069c069f0365c09e44e0226828f7282a9338199b46077167018f5b82a921791278089760376237690ddc8daf06d9036dc0dc20dfe037e011c513cc37742643055243b823d69143e50320bc8c8ab65d321b850dc48c56062f836bc1b640c6e42f8240fd1c6e0621056f4db4825c025c8155c4dad26f5a3c1d1e14cc841d9f138743482349919e4067c0341034ec1a7404f2062508aa513dc898b115d4d6a26d9136e512e4052e03ed137141d76054105e3a2acd258486a94355235591aae89af0679019e819ee067c036001a781a6606cc97510aa6062503aec0b802a276584218b019ee4d88469f03558098d0ef21faccda31fbf0552456381590897c322809a417fa18d60612030a136309b54875c475b332103a443f599b4893874349233dc0d8483d29b44cc840ee5055245e3a3ec80ee28bd745c50915c12f406c046c32c44c0f708cf2033e024dd0a58053e04c50cd781a9406a40479979d84b9014b81d7607da05e3a2f5d0d8086c246c32361d19e40cf7033e033ec1a340d4a03548366c0da806920352033e80a820ab3454781528093894260513812894a1e0cd64ed08c95464341001178e897e04bf81300101c0f074785334ac99080ecf4297098c557728c6b031a1354d19e40684069f814050a04854a11950682069d827ad0a80a99208008bc7460f81868211a8e2f438c21c650e348daf06d901b681b7406e10374038f80e420e4f06ed839280db812672695225f812fe04c009e012efc0ef0cd2b0274298c40a540ecf43be22e2934248aac699412710aa4865a667381f689a1485380539014e80ea8093f07cb21f311db4a63865df825c80a5c0a1f079da683d258487a94354a3559135e0cf2067b849dd0cf00d3304c599d4875d81dc912e4052e9a0938e318dd098a455313c025df8170096108cf70349035580d7c0d9707a3333c199dc85410559a2a380938854a0251217409302e33a0f82cce8267581fa991563d6a0aa4b252450f87ae82a0b309848f82e28371c4b40049b224dd4d0804820479883a4998e8eae03e303ec91ed68f7b65df922ac1e7c8f56429f02628151e04d6027421a611a668cf2067b81a401aac138715670400424e21549977e0f9b083e2287c996c84761cb823a991d3e8751429f02a3c09ac430d64ab4c992653233c80d4c4ca9079d23cdd151e04d605252191819960c8b195f4c9f43e0acd783d741aa4993acc9f429f02acd0f828a8f0f5d0f675c6d8f4f83ce23ce91e6e8a8f6db50aaa09c3a1a410d248d264679033dc0cf80698069d8352819ec0d47069d1322598e83d1a1eceb3c91e9f4bba42f024d609b4410050aa48b8a04bd12e7d973ca84118898e4d5116e0e16449b211f808e08daf02149b5a829f339582a9213980a6c061c07f5130d90b2407f402a9331180a240b6621c60b19086b409df44d5931741f364c34450b8143079bc100109388409020501128112c089703a2130fd1cbe873142860316c0a048d3f435021a8519e4067a067d81b280d820d6f2fcd0b5a05ad930e0987e4c3d450b014321b4415498ac639ea1f364c3a62b18552878503eca1e8c15498ac61fca0aa48512986707f698594bd245ad1309c0fec073e03fa03e6c0fb407868619072a077303b6a5e0c285c0a180ab205578e67c278005b203fb01fd01f36073e07efa1e18981c224e134f81dc90802893649400277d85260857079ba26eca82c3f5997d807da07a3210010b800ebb03d722e9c28a6c1dd11e3918f436908d7a435f237bd31b68cf2067b836bc0c8c0678035c035d80d1c0dae06df016d03e5a8b72448502b988e88206a080085be058583d190fb40ebb03d722e9c28a6c1dd11e3918f436908d7a435f237bd19e40cf706d7819e00d700d760347036b81b7c05b48e930f9b03fa01fda5e741f6a18652f11142e050c1ccf83d190f5caa230da42467e5dfc235943941cf80f0c07da87a3076e0767c3d189e0323f87f54bbca1ff07e6a44681fd25d4c25c89610934e0bc106c04361236191b0e8cf2067b819f019f60698069d835280d3806a4067d339587cdcba79c748bd7a5cd0fef82a92287c11ae324e5b9881b8513cca58660e20b1a483ac38383bb2cd557e2c1fd80fb52e5e08d2a31208008bc765a1a25f812fe04c0072b81d281d2e0780078b01e3008080eee450d030ac14bc3928434c234c91a66869a4679019e819ee067c0348034180d28069e06ab01af81b2e0da609c382dfc0ca88caa5e17a191818fc0b5a05ad816b816be0f0a4783a127112748552432d328910c92093b04a701df128ac0ccb163081998199e064002f021de1115e0c6e477b22e980a220957462b02a180a602638152d023cc7880339824552a1c0147c86e14253236bd403c1cfa59f41318188e13da0aa4853447c90ebb96630bc746cba33dc1a6606d204eb213a91954865445f70302cfc0425c8493d2290960c8b86052f9271472b8c47e224c9141416b64af9251232c70797434690d1c8d1f4679033dc19f606c006cbcb09820032c2119ee0d97258712c50960e14264b290678467d233c819f606d006c3c3cb868d2347d19e40cfb03600369e1e5c33d9503410c09e142dfc911449c7446d01d7893f0857e257ea29787974154995f24af844bd077286158f2ea4e28e57116b40b5b07efa3fac88fc4499228292620952a0f2e650e81dc90b880fb607f703f590800849c449d215499448893b04a712a8c1e8c845c0288922a9679028701b98898e054b406e146e3212991b5e06da046b036f80de206fe039201ba8956807c164fc819510da08da64679019f00d080d36069f81ae01aec06c0034d128a00b6807ae454f0ddc093e6c9b609d5040142a922a6c091425bf6207a1261175e0a8b0314027dd13f489e7441d81049288e04e010b704f402a0129f4156687ae4547122940f82ca8a2549811c1113c4a45426313ca869db261834f424e90dc28daf037601bc40e4804a642450332e207c24e911ac046925150129950e486ec441302b7c920e0daf24f601b84815424e90aa48a1f09622235c867c3731131c01b850dc48dc744f3036bc1b640db7037601bc41bd406fe0380838280e400724036f01c2094b24a2464fc825380ca8b3c34253226ac153c49f3421035da8200a15490bc88cb6454d040fd141e8509440d8116815be04e1031804b4c0be08cca582d127dc162e8b4e275f4a3b44d7818b0191e06544368327cd19e40af203620c0e85e3a2f5d189405d0036030e7412ae8cf2065521a241a76064004f7a262c47d426bc0c581343719f08d602349321a45282a3c09ac04f1677f049c425122ea80bc0ca1e454bc57c9270065a82a9215800ee4840042a9214c8125e092e07db03f5954b4102a4370a1b891b5e0db2036f127e90da08da64679019f00cf0069a2500a209808b40adf60e9040142092108008d20af724f9a26ad648419510c921f0687fc3f2a0aa48cb6466d0335c565410010da08da64679019f00cf0069a259305e44376237691bb68daf06d901b681b760de706f58382c0e040719041fa131060c249d14269017c117fc12f64f7021a610d348cf2033e01b02200c17912694851402f6017c409c8052643230195118950e769388395c450d0f2e85ad02d6c16bc0b5f07972286818560a5e223f112648a0a0feb03af03eda4dac243dc94c3f590aa485e464c522b1812f404bc04bb04f011dbe8eeb03b8a97d00dd88dda531c0a9681b5e0db20c3021b841c3c071124ca086bd15bc0adf02f82a1c9181e046902d522cc8238c10050bc88af6057b84ad50824932102fc04e59169e11c61f948b6a93010d27434a233c80cf406c006cb01b461e5c2e982f043fb81fac8fb603b9210010aa48fdf64a82158015760532029a0a968205487c147b921b850c920daf032a21c401c5c06d04368a33c80cf40678069b01ae01aec069e02da0e0b01e8cc95844130c1f910348ae604878b768200b23bd0824892b057b812248dc6c8f051f9040064978a9682054c8f50370a37190f828daf036d019240dd806ea032a224d9126ea3e4036823699090408f307b9233c80cf80678035c035d80d3405b4141ca2dd9108e26a143830401424e215490abc0a1f028881eb91e8cc8a503e0b245091deb15d448b82538082484a246d7236cd0a940daf036d02acd1bbe0ddb029f0a95c7b9424e915be045a2480a1228920e3935449ba1ba11b5e06ec07178e45c253423cc11fe0f7244c5014f80c80e62e1274c8ce646c224d908fc0daf037521bb00db404a646e30235823847f1d11ac046909908b5b8ff8c2cbdc90c10050aa485e464698104915ee0469246c236bc1b7c0e2f246ea158065dac33e220582c5917e417c2126c8dd646db81c3091682c6a0aa486e10374040a90ac024da0aa48dae552d236bc0ac04b560802855242f2212650dd086e94375237591b5e0db2036d036dc1b5c0e2f036f037180e18102a4c302158091688af6057b817c10824845a60b5040142f222c5917e40adf02f8210490c140469263d317b0aa505524288b3cc8353233c81af4524e66bce36e12dc0972055904e1d910e86904349216f8177c0cf2067b8b33c0d9406c20c311165827002de50bb8a31587b30075e16a2426d827301d7a4424f3b9ec7416b88b143cee44c505580559114149c3d1805142c0a1702860286c1564055402ab02abc8fea8b5a05ad816b816bc480c07a323f290aa485e4465b320c0909807b207ad23d6d8fc043cc5c7d81170867c2b44152d04b196e620562055b02aec14d618604370a1b891b8c89e706d7836c80db407240727037ec0e2809f344fbaab1513340628182a05f0a414815491fdc471b23f010f3171f63085055b03f7d0bc88bb3046b84b110dc28dc646d781b681b5c0e2f06f901c5090388b8e045984299163485703e3905e4465b21878187c0c3f07ed24ef83f8c3fb80aa4c7e0184290f3171f60ab624102235c7efc23990dc28daf0717c8158200a17910824aea744dd0317c36b813ba0bc88fd647efa15e8162e8adf056f0ba9d18be17c2080285e4465b215a415ac0f3f47aba3ecd0fb08fae446b81170890e84714370a1b891b5e0db203760387c27800b3743363ec4a31d11fad15960738075781e001f1c0fba07e322dfe37251b790afc47de42e011f958fc8a08a16fe3d9a84dac7e10a1cc71b85bf8fff82a921585cdc415498de80f1b03f103ea80ecc07fc074701ff81ffe0f4e47b331c6c0eecc76b42b082ad815760a67029883ddd1f16c7b95319044f91fbc8e2f46d781b8425880fe763d684e2157a00494501ea2ead98b51e4148c0890b0a29a35e90d7c8cf2067b819e00d200d2a0347479882002127127108d7a46bda1af919e4067a067b819e00d200d2a034a01a388f3089060248010880944c37d422a398c820021271124e8414047b0206909448421731b049c47f3b0ff5121605b2046b84b11598086e14371237190b24138846d7836c80db40d7a435f236b81c360710071781c901bf60df20679033dc0b2006840348034a80d1c2ac4575d87679174c04b45791399f1cdc0e644742a0fde47f3b18f42710acd506bd21af919e40cf7033c01ae01aec06c00347016d08ea4aa036398013700928abd01f1704004da4237bd1b5e0dae06df038288e720ba723a2020692784884704850b73820021005104c041244dd011a010b6986502410af490828249e0aa48ae605d382dcd16e4848204858191856143e2e08008401489f2a80d1c5e871a44dd013b01b5e0dba080f036ec0db82fd4420922c3c104c08b3040d220fd084510320aa48a6b04bd11ba5733e470e489f2a80d0b14071a4276036e8203ce85e45381b4846f7a1be11b5e0db206d7036f80dfc06de17ea22c38161646ff426611168200a104913740468042da475111be98cb08baa12240a0c63260fb446ec4787844251af48cf2036004465e7741cf81d760f9b8dcb11be08a906d2122c667b60f0c420579dd093a422e04b190dc29f760dc5049c449d215498838441f221191a550ac20abb05358299c8d30467e234e119958d480edf43c101fa00f408f6e61bb8efb5184c0c6a088ca548558b486c04361236190b9c0cf2067b819f00d2c0d4a06bd01a480d481eeb09c40b34c1f8e87e461f181170225ea8700371236c80de046a5210b223cc095204ae86d30cce0cb5040045e3b0ff91854097e026083bd90c809a828d3444100fd305c105c30edf83f121f590b831a12883a46842347a1f401f4c46618cff468b03ff03ffc8cc319968d0e468543c610ff83f443c5887fc3f3a8caf19fe0f8c07e243eb2a8588c9eb17a8cf68efb07d530ff83e4d19958cee0ecf21ff0edf83c310ff80f40bcee460f844652a4298330c1c01b010d848cf2067b835e80d241388166985f2e1b143c6c0fd287765508410382a923e6c8cae0f1b03f101fa51e9c8f666081a25ea31f41001178ec64642b302b380facaa1602c0a1ac10d648d664679033dc0cf80d8e06d30eea832a4154912f4464243c343fe83c101eb10f40bcee460faab58369233dc0d7c4e220aa48bc7432d217a40bd40c73031d031d80c78065e065f01d101d8e07e007fd82f2c1ffc87b147a5a2dfc194e86d04368a1b491b4e8cf2033d033dc19f60678034801a981a5c0d4b035f0347c541e0bc642f121ee914ce0997230403f3d54ce0eea44bd04819135604dc3d2b049c5cdc0e644203c12c407eda6e4c3f9511c90afc07f607f7a1fd08bca45ef22f881cf80800855247cd9178d102e076422f6c3d1872b81d2a2f1c1ce01d5f178e0a500a6b053381d210ea2897205c310dddd7443a180ec40f9b22caa25b812de04b804b9025cc15540aae02ac04e1d0d2086914349233c80cf40cf70341034ec0d940d0a035001b088b8c85ae05df01f681fd645b68a0b45ad22e0a1f681fd645b6599f055262dc22b2c0fbc0fbf07d921db91f5e85b28acb0feb2204a15490f00078c0767a8d000ef08f07453581449cc8c10010aa48bc742c91165c0fb4459644bf813000f000f1603c6020381d9ea340078521de111940a6b028901400742a3bce0c4893f622325e7a8b11164a8b1842128801078622c681f6884240b7f88010b7f113121f682232935827110b5a05ad816b816be07da07f5915880aa48fb622bea29ac3b943fba1e141271178e865a45d501781199c066a0334032a9156686d043692152809600cf2067b81ae01aec0d8e06cb816d018dc92430b75263005358144a1c2c2e1814be0786024e2196988fc449922829147d127619e1229ba2a9812ce04b002a5015200bc08cce033410ce119ee0d07069f01b201b2e32ad05e3a446487968c6e4368b14a10c5c867a21bb90db511ee0bca06970352c092888ae6513049c432d22acd0cd40ccf053f81781867084b1067b8365c8a5043cb4360233c9936c10010da28da7433d033ec0d140d1f0493aa98024a412710cb484a2465b82f1d199605d002a101781896a44db05d3113f924208cf2035c035d80d8005b405eba19241216431d05bb2249d15e50c8a0d2086924679033dc0d9406d0036143cb820022f1d129c05420559b12d489ac8cf2033c01a101a6c0d3f035101a981a9e06c005138153189b60bd7618e8323c0c5829914368b0e750cf40c4a034a013c489ba081a6191449b89e12c900cf3431fc0c444338466b233dc6d5c15490cb48d1a036501b4019548654463f019000ccc064621e4311d418dc86c1462b019e80d50054c61dd016e031ca0927624b223cc0fc20fb3479fa1ed978800a8604cb8ce6051f4100118d60610088ca1b010d828d8646c3a33c80cf4067c067d834681a4e06d406af835dc0d740cfa066b216d0193e26494485020698654092a441389578354a355988f6355e0bc88cb661e1218f80fdc8fe647bb23e290f4ca46f59e410e3054b40e074f71c3968200a17910ad20ad603ec23cfd08b8316e4a0f8b3686bd21af91afc8cf2067b819f00d8006d2036643cb82a92299c0a623d9e0fec441c220f9108c1f36446a078d81f8a1f3c2f1d883a4454460f8a85818540610061301e081f9c07e807d71114c17ae86c04361233c819ee06a906bd01b500d25111688943f2a0ab01387434821a4919e40cf7036501b400d85111e16bc07862209c3fe83c101f5a1e5ccd410aa48b5a05ad816b818d607e447e3a14485688267d152d110dd0a5110be37bc229512e78a9700f5887a047bf2c93c7b7412710aa48a67029883db91efc8640053f8335984862ace0fd28b5e88250f0f07db83f2d87fc1ff208008816882f0b7f4ff504004204810280e74c3fe1d1d0400440b83acd87fc1d9a42561f5a0fc443f60fd305c20eed0cb646652ce78f80c23cc493c17910c150ffe0d2086924679033dc0d9406d0036102dfe1e5c369a1e5c8db9ec74182442dc2d7a0a24295923046e3948908ddb490e1b5b82df0e5c582068c1f0613878410d8086c24679033dc0d120d1a069d835680d600d7a03494134a1f203f2916bd050e183f0f861f8e85b10fc90fca45af0309c3c2086c04361233c819ee0689068d034ec1ab406b006bd01a4816fd04d20afc430c45ad02d6c0b5d0f0a71f70da256649119065522f1d0cb48c7f033302f5d180c31ba8722913e550281c650db40ddb87290ab344ff09eb824e22f1d0cb4c361463f83338863a439d032a2323c17ae86c04361233c819ee0d3b0354835e80d9406920559a178118dc854a02dc027f80944892744a789ee85e3a1b410da48cf2067b81b001b2ece260802c1640aa50552428904f01c7dc15490a24044607eb30e147efc37bd1be48daf036d036b80dd80dc68429040161a785e482f222bd815ee05f061b784d04717c1001103486784679033fc1a3476d61a348d1f4679033ec0d800da7088c819014c84100586d617920da0a5d50da30adf056f120a954e04a68200a1791088c4362618990d3c3d0d0d443d150ce1865c8cf702e802ed864ee854a866b22a249e021bb11bb68daf036d037bc1b66071937bd18380c1997d295a20a9684cfa434844efa2b7c15bc4a9e080285e455a20a9684cfa04f0619f02c5d15ec0af72a170552470ba97d10db404bc06e331e9836101b482232a642093894564251233c80d24b27c467b97db96748b39953209a230da90400424e21b091b0e8cf7067d81a4819f50c7a0800849c433c01a4066da206a178e8d1a468fa33c819f606c006d382f5d191eacca1b8cc94a307018330ba52e6e011ce88d62faf11990a45417c20d890b190b2442ff42df0a131123e088e031206e441fbeafd60aa542c7475d90bac178e8b9e031205ed8178ca5ac0dc8835e91af68cf2033d0359c0d800d6a058f82f5d17ce2caa27108d7a46bdb0b7919e4067a06b3835a8173c06240d05a2c7d0b3cb1b61af48d7b46bf2bd4019e4067a033e01b001a0c0d6a06d501b30178e8b9e0312096b017ae8be705f305ee5165cace602a10456875db918875d909085faa428a42cf0b570851885be183110a0c31ca07725705883e91facaa6116f4024d9126ec2b160e80f468200a1791174e0f4642f0a173885268def437c237cd31b68daf06d9036dc1c360dca070f838fc1c8c059116ed09b25852a058c459d210b018340c4f2b0d0ade06658c8b8200a13c113be84cc04cd0215c3228104a7b1cacd52701427d6136011188506acb85cc92a028340424e90aa4b96458b7a2518129ce5767b1c85be03b9222380aa48f4647eb23f7d0a2005b020e802c6d16348ade057b02bdcac342dfc3bb488795f8c138402171099184ca85be46dd31790ee5397103b9212711fac8fdf47f7b08650b6024571224014f8846a393543e0a23cc36f68548054781289847a8772424e308b01fac8fdf47f7b086548ae2448029f108d4156687c142a41454a109a22388436b97620ca422582290255d1a4e86944679019e80d0806865c010552570387ca44fea093649338245c84508ab78283421943d7214a473321f0653e809df44df29fda10e8fd68374237591b5e0db706d7038bc1be66f7a0aa4851284354212842f097a64af0f72522b8fef8c72ae0f828cab7f028d44f019294967e105444650d8086c24679033dc1af4069205bfb350a0e5a16f864b8420414cbacd6c88cd07c044de055245e3b07ad174e145346bd214485c1e8cf206b381ad8163c227a0c7aa17c80be80c6f462dace5852f844650d848cf703492c8182a923f591fbec1dc02890a9684cfa2b440def0a97c4b9e07ae52b1886c03e0c1701137c15491fac8fdf428902d98452a267d15a20a9681e8caa5f029f0f72870b238691b5e0dba06d72fcda0e1a44650d848cf7034901dc914be0b8659030fef60df23f5927808b66509118e503b923f5916cc22a217e10a1040f5c8fdf44732316c28a688be299f049c44b7025bc0970097204b982ab80ab0044620c9a3aec09448692467b81b082232419f0ee506243c35419860ca015490a242cde031207afc7efd06501fac85524289325785c50fef875d812710944b9270bb8a1a410d2493840679033dc31ca06ca036801b0818e4946214ac905f95a1e229211e923ce83b82e6443b54307c0c38113e5502838bd0e32871a46d781b681b7406e806ed81b7082b8415f60b4225c80e90392713190770a0b32e5d43a44bf5416ff0552132e0a8604ed2137009bcb90e0eec876604b92fd5848f86e381fdec14d42df016281d764152113108db9eacc1549724e1387566781449c7dc9a1041f407c1475d8295c0c922cee432a2e4d89c3c17060a142dfa081c30aa081c16c082748af60326026f816349340374b0401497d8a7f5082486ec456f9341824e304b912de04b8039f03aec25142f190bc48400424e215490cb4b30e20822102008900449044b01ca00e580e6b039c01d001d0c0e8a0403024f85428872e473ba15b80a6c05121ec2819a013dc0e5f4dbc839e90b6222954217092390b048b6f04932125114b423ee1d76cd4281628aaf02ac02a9c1556073e075d812710cb4c0c52076a17240b941109550fa35e91afc8cf2033e035d80d98298f0c7140c747cd81969817a93840a1d050204d060bc642f12c5f04216849c45e3a1b291b2c8d974679019e819ee0684069b034fc0d800b9e034f0356c0d640bd753430f6fd0b0286061ccaa301c09e48a0644b33240832d232e912c502f1188e0c724366219f01afc110907cda26f9926bd8ea05a21b310cf80d7e088482f191f360b9e7b1d17b403fa03e6dec74f5500fe80f9b02a922f1d7b108a16050b8143014340a1b0559015500aac3f8d45e5017c481168e6b073703aa80eac0eff03e401f440fa80fab43cf23c990f54853619a4100d480920edb47cba3e6912f4f7021e5cc01b448f8f75c80620b6a02a92222812f4407c2035a11d00e5040352024ae9b8200a17910ad20ad6039c03abc1e7e8f57601a901240fb08fb35f62216c4649c845c03142e65a00e0fb980aa485e445d9900d480923ef91fba100dc80780fff07ef23d991e9cbc4547f3a16c4225eaab544dd8303c0c1208d70370a48191b5e04cc0388038b85d4e8b57454f82a785d94100136f28ae705d38f8317ff08d7a456d033c8238c8d67035b010848974f714806e0fee1f480facc3d0c17917b8c32da15ae0c461ffc100949c4410050aa485e4426102618130e0e5b03a601e281de4877a44453a9086bd235ed2f668cf2033d02e7c1ace0d6a058f8b2a8394bdefa0089004c802a3348076f01d2600741ca00e71003a08e80eaf801d072c074b0cd203b4415497faa8ad706230ffd00e540774077381dd91dd60ed643b521d201cac05361631098f47ff007715f45a10b864be161236f28ae7035f247342c0c1001093885525fdf8feb47fb6844802248225c0e800e86074721cc51cbe8e7a4595a14d858c4263d046b835a97c0a867a021701ac42c2410010938b3484475023ac173c77de0aa4bfcf429b03a380ecc33480eed3fab5fd68fefc7b763348439483afc0ec40766474fa1d391d6c875c5631091c17b4efdb60800849c4dbca2b9c174e0d7a435f233c819ee0678035b01b000d1c06b21d740b2d908940897168f0e8a03b23348849d215490ee80ee703bb23bac1dac876a472b01dc158c4263d1fce210b87c18f872544618285fcc211a90ae41005127484680235012997f2084cc09223df882a92ba887f14a05e19963f661f733f8285058141013b48df2513c21b6819dc0e0f42ad3f7f5f9e23aa9f3bcfde17ef80f267e79088a1f9e23aa87df43b6e0aa4bf3c473701d59eeac3fc81fee0ffa43d221fc10fd8bdca1ebf3f6b07a53eb282f2232d97618a88e0802becd0bc90400424e22f1d173c1793431202f191af48d7b435f233c80cf40cf7033c01a880d4c06c00683034b81a960d6a0367036a80d640bd74d0383359180e0c57060301810160e858149b0a15b0190c8456424f067a510348a2742110a4a820021271178e8b6a1f730fc69173c1793431202f191af48d7b435f2f8b119e4067a067b819e00d7006c0068301ac817ae8aea062b830180b02936142b601159093c05b4040d21089ec64fc09085c3e0c1f120fc497bac3e1c44450e5682a921e501cbc0e9b077783cad0ed2b926478fa1e5948ba845c04bd0235c0b6228831b5d3eea1f3b8fbe81e5c85525f7c8fb697b843b3a6680f8920802893a42a92207c0820044c044d011381d0e07460747a1cf10e608e7b429b3dc7823a01ca41d34be4f7db50400424e21124089408971f040f6ed36f28ae705d3835e928a42d1e7cdabdd71f6a23a581d5e2e137bdf3e770200a15490bc8897a1f620fae50984098604c381e281de4878443bd23c2d11aecd9e196c8fbb07df01f840fb08f5747d9af661649c863010d706e19f5881e851e9c87a407a501e980f44bda51e6f055242f2232d97d2a0fe743ff03ffc1fbc8f6647fd0235c48e0a638022e01b851b5e06fe039203329153e06301753a1429099809bb0921017c1189eb7620bc88cb65ee283fb87618263d15118fa280fd48f5a446bbe0599e6060a11eb68468155aa6d6d0c300e2f438c24649241c0daf06d9032ac230a1206470701b9809b8493a178e9b7945d3835e9478e0cf205eba359c0d6c0b1e529f055245e3a1d200ee80ee7076f01dd91dd60ed643b521da00ee085361ed28117054462c6203b8a237d36f28ae705d3822f81af4a3c7067902f5d1ace06b6062b936e8200212710aa4891f1f122cd01086208ea047583a581d5e0ebf03b101d90094007665d7423a7d0e9ca2d14efba14d81a34ac6205cf0a88c19e40eb6523801a101ace06b603ae21190163ce5f6178e8d7a435f233c819ee06c00359040d05ebc247c7c14bae85168a347915d4067c06b30b0782a9222280ee2877043ba03b9c1dbc0776477583b590ed48768123a214d81b5cac624fa31b794573aacc99830cd15114c2e780c481524178d093a42a92a88c544808df4253222cc153c3df846f7a89e11b5e06305d4f04014da426d6d0c300c36038d2b1811b7409ba47e50401475f81d880ec80766474fa1d39556a9ef1151186d6d0c300c360717a1c691b5e0dba06dd8377c1bde0712036e0aa7c29bcb18248aa154a11141d261dfe07c803e881f501f568f9a47cba1e791e4c87aa429b016c408b808d75e0305b15eeb061e7b4d0ff703d22bae43cc414d85d361d267b1a91c20800881a42b7015d82c0c1549089007280396039ac0e700740074303a281d1c8731472fa1cb91cee8e7a429b0235c7b4aac6210782446d23a4bac87a54ad104cfa2a5a5bcd055244b904e1d0e9286924537033dc0d8429590a312e9b8200a15490bc8856a056b01f611e7e8f5747d9a1439cbdcbf55eacc2229511c2f1d1aec06c0089c0b76832d232dc1d76f60a0cb48aae03350bc68200219697abe896f04b901cf8270ea2620bb8a5f940d2086914349231c919e4067a067b819a00c440d5a0358035e80d180d7706c7833d81ae606c21e24a2efd0b68040216f7a44dd4d181222660e073e17ea8853c7ab29408178d2ec917cb23b780ed007495ef50400424e2f3b87a3c8449044b820187a760654436821b450da48da64679019e819ee067c03600356c1b2e0d660639218e10c48062278933d264365236591b2e8cf2033d033dc0d800d5b06b501ac80da40caa45e3a19690ccc0cce063f8165817ae856e731d0bc7432d231c90c708c06033301888260c32aa7a2806544655219697a30066618e506ca467901b0071c82f1e0938865a436821b450da48da64679019e819ee067c034801b001b1c0d5b035f0365c1acc0c72431c2e53579fa85c802e48bbf87cdbcfb909fa6ac820021271178e862409c3aa56428c408eb04770201c78928bca115b862e850b0285c0a180a1a050d82ac80aa8055605578ed7078b43cc71e61a11d00e500eab03b001d691d36bb5e5e29833c80ca88678034801b491b4e8cf7067d81af81a3e0bc642f12a99c30763b8105cf01d251114ba6e08900729039b01d05e2b4f27d79668e7f075f01e241f740f474797a44251f96bc5146bd2222819e40ee6433c3cb287cdbca986bda1af90cf40cf706ad81a380d6406d21dc40caa9e5381cf9e29c3a581d5e0e9a43a72f14511143c3b1231bae88200a15490bc88654436821b491b4c8da74679033dc0cf80cfb033c01a401b1c06be06cb835981a3e110905e32178978ea3c72426102618130e072c074b03bf80f140f06477921de930760b9e153383c2d0f088768446b825e99b3c1ce01d5e0f8e45a90f9b1d94af19c0e7407e6075981eb10f40bbde42170acf8a7e41cf8178e865a4334018d978b6842e044507f68160e983b0603bafa9e28bb1f8537839ac1d540f9f1daf233c87764bc3b1df18caa87cd81cf8785c8d1f467d8369c0ca8bc3b19550bc745eba15b8180e16060bc88c660c28217c1256230ea0aa48cb642b20157045884f02178e865a5e17a35e91afc8cf2033e01b000d980666063f8a82831b4f05c32d41001093885525df7a23a811d60476075f8201c080c0eb3474faeba1124e0a6b04bd0eff5781e0caa432d2f05919e40d7a06670bc68353019000ea289970903226ac09b86de20cb486d043692369919e40cf7033e036380d7c0d97034083598178c85e2421c0ec19160e85a158bf0654436821b4519e4067a03530352c148e0ea6426e0481909880997051707519df6a1fe9ddbc2f1d77720fcb03f301eb177bcbb5e467901b00775886d04369233c819ee0d8e77550bc7432d219510da086d14369233c80cf40cf7035101a981b1c0d2e06a581af81b2e0bc642f1260ec173c07e447e3a99f477848cce1d7d22f2875eaebda0aa48a2607b72299c132e09da44d581370148c3dfa77023ba61daf233c80d800d8e1dd80195154341b4a178ebbaa467b81b481954ba64457106be06cb82f193076ec1a0aa48b8f03fc03d7922128d7a46bda1af919e4067a067b819e01ab606b20369019511954bb880773225e80c9207c2426e04819132e099a0930a3dcd17fc0641543f040053210bbb11254a64102c22106592a410010aa48a6b0533814c476bc8cf2033c01a400d4c0d8e1db629908125484945db721f091ee6848476bb2ad21577ac5a8773053e91daebb5f4369233dc0d7c0d9705e32178930763b061d7abafa83200caa9dab865a847b881a832d215f8769e86c04679035e80da00bc646670caa820021210092888460a45393b1d6321b410da286d246d32369d19e4067a067b819f019f60678069781a981b1c0d2e06a581af81b2e0681068f82f190bc4bb321d95a1cb01d2c0efe45a9042e12a4a222c3fb4044603c901cb959f4ec9c0f24072e074d22d49d810eb241f363b21439c03abd16a4ec781cbe074e45a93b1b474501d9116a4ec4d08e80729075f81d887370399105cf0eb69d858e7ac173c22d4439401d001d0ce6620c3cb69e45a88448039401d001d0ce6e2178e865a43340e63dd7d4154914d60a6702988eba075a03ae31d7722d4832d232dc0cd0062e0c6d0a27541f049c45e3a196928ac866802588b45831b41001100c080b039a21ca910e691a60800849c4475023ac124e1d220800849c45e3a196914e60e6a03aa01ed10f788eda45232291d0908081a44db223dc17940a2e4f75892a832d23378178e865a4334018d9180c810214de0e6b075522d4849d21549178e8cb6432a232a90c8c0c7e1d4fa29dc0a780eff03e401f440fa80f2643d521e79088c3aae4533814c41ed4acd61ef50bc75d3703da90c820bd7432403de909b8052647052382d1b5e0db206f781c61cc8410050aa485e45d4121308130c0987072d81d300f140ef24777a1de9088c3a8804ed237bd0df08daf06d90cef51bf60a8a502f055245e3a299c0a620ef7566b0efa8200a24e90aa48bc75d32a104411e40ec6076583a6d1d3c95071d38a299c0a620752566b0ea785e3ae9b8742c1d4a48de89970703a1c111b5e0db2071781be0227c4d1a74c63cba73482f1e1fd4055242f2232d9748a863e074501d180ec80fa603d321ec9088c064007bb2299c132e0a86051da381d0e088daf06d901bb00dc413c0096204b181fccb98a0fdd0bc75d0e21ce01ce60eaf07c703cfd1eae95221d1d0e8583db4154914ce099705430e8b0744093c043762376d1b5e06da06f78381c0e04e88e0dc286e246e3236bc1b6406da038081c101be40a3b44ed2137051544b10258c0fb35cc507d89ce98e7ac74000feb02233a0f836e323f83209140896228a71203c8c37030c813b0930c3e6c740c8e5f5cc8839dd18fe0bc745eba3018bc9c2f1d45708bc7460305e4c732ee68e0aa48a6702988e7b873ee39f445e3a1ed159ac1ef2178e8e66566b07349cd1a2f1d180c0bd74320819247b3c2f1d0ea2acd61d4d0401449d215490898089a044d83a1c0e60873242230237d0dc286e246d7836c80dfc0e2f06fd844f831b28ab6055d8283d13ae27ce0802893a42a921570157c05611cdca11201134089b039481cd81d0e073242230e68d178e8c5606030142517ae8dfe4320836c848a68718227d39b7734d2a98278105e4465b230f80c400f4a43d821118278086ec46ed2609d1b5e0db206fd037f8202684ec0a1104461ccf93c0860301969199c06660bce063683762376d55300daf036d0aa1079bcb81ccf9ce64473bc1d3973223ada0800882a041389ea8a5284009319229d889f19f3860306368605058185d584b485cf895790df0caa89c42b3541af486be4679033dc0d8006d2166d97de830e058c8241019181356292a18ae05740b4908d702d88cd399e641d450a7cc95616fe8dba14bee596085c044612c68e9a91270fef823a03a581d540eaf075f81d880ec807664759a1d3970f21d7216fee5361dbe8e5603a401d240ed00ede1831324a84bbb1f19cab230ac30c4872e079783a699adce4ec729a8a5f052f01cb81d3407695c8c08db9764c196972820bc65ca2a33c80d9406d016858c72832d21b00199c137144dd0d7a46bf233c80cf806c00366226e832e065a8200212710892044a11b711970d210401449ba50d50dd08dd6456f836bc1b6e0dae03860104915ee2c6a108e2dda14bc979272484e1e0a180a1a1e3d0690467901b299e5c1005196c8bb302092c2e508d20af702d4a19d05d9416b9131415490bc88c660374a1ba91b6406da036f01bc01c3e0e3b06e30c168095c912f4238217c10ba20ac7055b81820181e062a10daa16a059bc2b7c272c8b4f162f0401449d298c0227c87ea4717a1c650e348daf036d036e80dc20ddb036e0239911ce8469046b128382630311c09d08c6e427f09eb8647a2b885e3a18b013fe09fe05eba131813d692d409d10a8f026b0e33d19e40678035101a98144c33b04699a33dc1aacc6860d52c686196c8ccb06250332918dc8c97062b0676849d21549094cb39e454f018a0f99c1549196c8a8a056522a680a9c09e70665218a09a8c28fc716085ae19258bf5460c4224e19250fca9bbe8e2a01f94b8ab45ad8fdf97ea8c188449cc9060b3c387703f703f1d0b64387e03d0acd7870008f5a45470235c70a2040142f2223990dc28dc646d781b681bd40df6037f038bc0e400724070b81c8813cc0a0f4284a423424ce35da4271021680c602bc502f821938162e85fc195d049c427a0e1e40ee0b5f36e25088b05c5288882d883fb87090afd55af98dc5070b807a05b44826280a7c335e1a8fa5e140f58894e047b0dcf96d3086e14a13236bc0cf091754679026ac0d3013a270a2112f5420ad609284c8678467b233c819ee0d3b034e384982170a0e50d308d324679019e81a6c069e1c160f469c14210b8507286984699233c80cf40d36034f0e0b07054b830076fa91750878044006d7236cd1b5e06da03708379c1bf40df755011d8b4445836b924bcdd761314335e59bf076a444587a082a9298e0225eaa5a0370a1b891b8c8dc746d7836c80db40db706e581bb00de20dea06fb01bf80e200e2e0392039381b9406f0037a037ec1c3e072603750385c0e1012671bf2827986ffc0aca45470e0000ed4aa510f41053e19d51b7b82a9217910ab437f648468a0e964ac37780ed5040142a9232d91dbe87a059af01eb12f0a35da4284a971d10360630042b83329093085460903093a42a9232d908b837bb076fadf450ab40a8b054503329094c88d605d787cb06fa6210a43182095862f03259758415491594ade44547013106f9007ac426b04de1b6d4100512748552465b22a78153e04a64665217440c500cdb42572321d6aa424e90aa48cb645d9842345ac2abc5192b0dea0094c8a8a05652b7916ed089f204f3a235c0a0c0a9f5d83055242f2232d911ac379842ad02a2c19948baf025b2123915ee0b1745aba2b7818bc17c20aa48aca5bb422a784f3c15490ac00562055b02aec14d40a6605370dcf00ee80ed743b623b781dd6376303b82dd750dc28daf06d70ddf41dbe9d8b6ef70b5e05bf2e3582bf02d98532ea10666bc0ed64bde8d7690a128af7062f87c7458bc2f1d0bc889ab04d90142917ae8c5f02f885f08200a179113ee89f34627b41182d70a609085c324b076faa65d91f4dd541dbe8b5e1539aaa29085c2fd10897877182bf02d986e8a076a49632c18910f604420ec5a2d6c1b5c877146d78dcc41bce0dfa5501098a19af03b596e7c077145ad8c5f89c0440a966dea9d65faab30d05ad02d6c0b5c0feb1b3f23f7d6de687c15b950f7286fb237dd1b5e06da0370836cc3b1640aa6be6371404f3237d91bee8daf036d01b841b66371c0ec5840a82588347a0f430f3f5a57a262866bc351f4962223d8085cd992093884f41b85a24ec120cdc3a0c60332a0b800baa65c3087b50e5049c4251223d814fc36fa1b4c22638131e1305027521a611a648cf2033d051581a0c06944fd31426421a019e119e406820693822bdb6e412710fd00fc747b723df91f5c35f31b44a13d008b836d94a13210d00cf08cf203410349c0d5208af1b6d8128911ec0a7e02e8095782a4029fc559c12716d68894e025121520120c36ce0239222f82f0ab4bb679b06e146d7837d813ce89fb1b5c027590d308d33434d2d2ed19e40cf7033e01a100d4c0d56068f0232d15668492426c251084c70263c260a0a7f2585049c449d21791196cb3c81b46a1b851b5e06ec06fb038bc0e4804a644f3a2578094488f6053f0da61098809fa4627818a00be08cca462f82ebc192c86d613ac8d324699a1a690cf40cf7033e0352c1aac0d1e12e28a2e849d211c948e008d6232d09e643d0237d91314335e1a8fa36bc11ec06e11b32210b88154d4f06c8407e807e3a1f911edc8f7e47d70d97c0f40898a19af0d47d0f5888f61b32210b8284c902a433c21b8519e40daf034c0cef5135698c6080089d659b621a616b801a6a080285e4422e0cf29679009f745fb818a06ca0883713f42135108d206f454a6a0f0849d232d92054a8700370a12991b5e08d6037f01c90693c0cca43d6218c0284cd7411fbe85e45b1d2d85c1eec07b61b1b0f6f82f221ef81f140f7f422e0cf29679009f7431082fdc6c56887b02210d0d466c0a1ca127485e452fa0a1c04c70284b59e621299211a05f042df01b8511ac0af61513a36bc162e8c560388016602d5410050bc8b5eb12fa0d7cc6c1a856902b502c590cac2c5e0938893a54380129912bc08d61a4f0128911cc88f60370a36bc1b5c0dea07178d5510b7c35fa5a071426997fa24a967948d1e4262019f00d34275a0d2086924679033dc0d300cf60cea2509941c4100510f604421aec8a1c9082488d606d721b611b5e0db20370837ac1bfc20f01aed0d2787ad4d6112e3c24e90bc88bdb03ec2cf2909a8b43506f3acf15078410016b00842e043d811086b728f3f43db21ef967cab35e1a8fa1a610d34b36c447b033c80cf808a7033c034781034848409250401424e2a1c90824895e06d721b611b5e0db20370837ac1bfc358b59f2a1a611a648d33434d233c80cf40cf7033e01a400d280d4b06ab034780944a50f02a002acd6b2607b843e02262811ec0a2e42900492846b0d61408e4889e04aba23d81eceb3091e9f0f3a43ce21e8911ac35851a4f0f3796282142518be272a0b7c33ea1e8d040142f221f056ae4856902b503ecd1e7e87b652fa0cd780a7c351f5aa50b169ab50d5ac6a9ab51f03d0a1e986a5e1e8a0b7ccfe61e8c854019848d5286ab807ea47f303d6d508208e744732116808d4046850e525f41aaba36bc0dc2102a5ead0dae06f5038bc1fdc287a541d02bd815ee0f5a44e533c387bb03dbd6a5e1ee2093885be19f5250990cf08cf64679033dc1a340d3b034e013c81894326113dd093a44a302538685834891a532d2b069ea352e03df03e280f808f7f5420902a9a820239d0dc28dc646d781b681b5c0e2f070b8d4816a3e0f3f03d0a1e9941d41ed9a83410010a7c098a19af0d44067cab36c434c234c969768cf2033d01a101a0c11ce11971426421a019e119ec8cf2067b81a081a76069c0457136987bb0a0e87b7c1005116e08b203f701e851ede87ea43ec0cd781eb488d709622a2050dc28af7285f042e043d8d3b1113c08b703d0a3dfd1edeb35e66d934e207d981f010f449d8b59f2a36b969768daf045f2882824e2d3340f7c0f67479d2762d0a7c33e546d721a611a668daf0679033dc0dc2069006ab0a9d409448ab342a507a882f22d3090dc28daf06d7037a80dfc1d8b45ef0d2bd1394cdc208e4aa75045f0d2ec67ca04ea426b0f37824e21a610d348cf2033e01a401a540d1e02512d0dd120c05dc09290f3f43db2cd787abca05d67ee8dfa46d7836b81f6c762e0fd00fc743f223db91efc8fae045b8d27514fecc260bc88cb643d625e1454ea86e14371236bc1b6406fe071781c900e4c0509462f818c00be08cca46438174537cc10050988345a1a4183f1d681a1e8268de347918f4823990f428f7f47b7a1fa911ae335e1eb505e44371237191b6406da037a0385c134e861a05fd8b1b8200a1271085c083704eb226990d308d3346f3a33c819ee0daf0348035581b5c04a24ec5a3cfd0f6c87be42a41b7b824e222d81f9485c01a25210b813ac8698434d233c80cf80690068f01289092884b165d9040142f22239d0dc286e246e3236bc1b6406da071781bd01bf60e1709a8a2fdc09a8840e041f0c80458dc1520120c12d20bc886e14371236bc1b640dae037a0762d17b613520b7c065619faa131067e80f46445b03f291fbe8fd647f701f051f6c090b1a0e210b99afc10050bc888e7531c0c2140dc48db2037a037ec26a28bf7026a217c1107ca8c62e4619e20fc88f6e47bf222dc66bc07ac4bc28a9d50dc286e246d7836c81bd406fe037a0cdc10a1289a6462f8206c4e54cfd07a34889034c422d82436239e67c4849c59f52509919ec8cf70349012891ee487c142a4338799f2a1a690cf807c1468f245e8275227591314a08667b807a1445b0486c11ce842e65ff08b719e923d191f6c09f3490d837e9258c8daf06d71d8b83d023db96616921b021708e7826b04ea82d892c582d7179e99e43371826b33bb849d237e94fde8daf046b1ba682a92287c677a925e258904ea59200500849d21bb0934c1a410d2286924679019e819ee069806a7033d81a8e0a260200213a93dcc0522509f8108983d41aa50d548d564679019e819ee0678069b01a880d3c0d4b0699b395849d21549196c86ec039208734253424e91c0ea1f10e09040044c5013a13dc009d6440d21050104e325544f52289d09ac13ca17ae862c18dd0400432d226280a7c0ab34354a1aa91aac8cf2033d033dc0cf0069e06a5834cc13ac9ee0040d21050104e051a433309ef822e09f3846ba5c78217022799b6411e8251426280a7c09d6434c24db4699424e908b824704370a486d1b5e094622eb08d641e1247309290a8f026b137c82e03355836021b0919e40cf706bd01a499a844da10a5c2b4046c3a4bf8a134127149568f1e62d016aa0bc485d45bdf2c5e435827a455694cd004452abc7048388b490bc48cf205b7a9dd824e299090cf08cf64679033dc1af406925907049c45e3a19690bd40c76063b81978197c0fcf47eda2d784c8833161991a99090cf08cf64679033dc1af40692661f040049e10125156de05e254c1a2dbc0d2086924679033dc0d600cf6553d049c468d21a3919e40cf7034801af84942128a0c225dfa16bc086f56190bc7597c0f7e826b02a3c9614b7749c4435e90d7c8cf2067b819e00d8006b2596d0bc747bfa39dc1fb60f070795a3dbd12160494468d2347919e4067c033c01b000d3419d44ced97e9983f3167824e2cb8d096004a243492a93d19ee0490067b26a999322a82593bc1001659a32d44679035780d700d7602da0c98115e6b274442582a5d94e4127164c88a9702a5012c86526062e6531040045e3a19690bd00bca1941233c80d040689068d01a581a760d4a06bd0c9910928892742f022a980a940548020a033380cd008ae047daca6165128c060603819e81aeeb7ee080086c04360a361919e4067a033e033fc1a340d77035d01251124e85b4020a02dcd108e21ce1a5406b806bb03678e95c19691af406ca02f0219a06374363d0d9086c9433d033dc0cf80d72035e0367c1a5674ae19e60d3706a30509809e40a2704f72a0f85e3a1ae01aec05b41930230282dd419691af406d002f0233394c8419691aac06be49c304005932233c81a540d5e0579a212cbc3410010d120d1a035481251124e8ab3420a029fc47dc19690d520d7a49c3094f3b3d0baa64bb06b0550d86b284838b738354a1ab119e40cfb06bfa2d485b314098846986684c50a2e85e3a17d82b749884200c31280a8227ba151e6dee0b624b0e16fc226f2f3d22042f3d093a42bf0c910648284a418bb8ee7849d2251c62ee3b6e64361dca592810026416154a0aa4852802b00c871193c0a66029b029a80ed88769476baa6096446076a56fc26d240ee285b214380c15d211a8e2f438d236bc1b7406e1036e2fd4982b0c0e10ee084d605b30a10445423b5a59dc1dda1274855244bd0c5d9128c094e18f88c8001fd62ec95906a29ac14dc0fee63e7308d190520fa8288afd487a3215490a2208b60a062239d0dc28daf071783fb8846c16480aa4b08d1845ac7d91e948511045b0239d4364a52e60788f4647f72888981e0b59986041271281013840a1d012895f8c0f0e18c2b1e8845b97cd82a923f29636a9b490625841dd0d948d964679019e81ace0d6a058f8c7351fd60fee07db03f7d60ae85b218e1a14481e5c8a5e0296014a84fae1f061fd6305742a923fb81f6c0fdf42d90c70d143e31a20f5d040158df244f962c8881b2379040047972a6095536081a421008b512378108d41f5055247f58c6801fac88b705b303fb81f6c31a203d72287c11ce9ff14f8d8a1045adc8fef423407f1d83bc15280a822ace1fac88b705b30c6400aa48fee07db03fbd14b60a5e052b83dc91e5c87c14289098c9544c15491fdc0fb614208c44c11ce89374289023f81e5c852c1ee505524294029ac14dc053402990c1dd891c1b2959c6365a62f41272143e4b124b505f6a16fe236e5ced0e7e03af316f82f229ac824ce0b1a483a8873865943fa98af415490a2212c6422e01b89307e2cda24bc1c420802a2070a180b1a8200a4548227c88e6438d211a5078cc56c7e54245c0914a1ca0802893a42a9217916262856902b502b580f90308904bd02c591c2c8e174386236bc0db40db7037601c401b8c0dd6025322578627e852805370b3b87e34127112748552449b224dd20f8896a04b5814440b520f3f47d9a5020270860f60aa4897a18468c3050b240feb188b214a014d60a6e02990c49041f4bb2659dc2e32479b23e2d0a7c098a181c2312809ac0c7248cea1b2909e48cf21a6d30eb07f701f3988641ba11bac8daf06db836b81c5e070c50753106107d0b9d9281005e245d38fdf820021549508230f144130116808e088e7445f01448143e2d664a1d020691fbe87ae45d382bbc27008c5b0a3d0b4b8200a24e928a230d602092457141d43fb80f9c04015861aa10461a01451186b0104915ee0b1a5359242351c5e871946d781b680dc806e806ed88f90240c36b94dce0daf037201ba0090224de1274845a056f811c111ac04a643762376d1b5e06da070b01c64211a2c6e41f422c55ced30bb1fad05524535829b81e56ad5d1fbd308b47f5b0b68200a36b80e204f1a1fdcc2c60aa48dae4842a36bd3ffc1f380aa4b03d17ef0c18d0802b09f440d82bdc08d20fef54440423551000e2f4238236bc0dc0117a0802893a47f7a9ac9211a8e2f438ca1c691b5e06da06dd01b841bb606dc02532104911ac041c08e10b6602d903f5936923f7e16cc05b203ec26d247d9c38591c2e8daf036d036b80dd80dc65fa90b66056f811685aac239e0800881a48e1887283e0a3dc9189487321034883f42621ee0849d238591c2e870c4a28a36bc0db40db70a1c01bb01b8c0dd602382501025346d258274c1416f8c10010d948d974679033dc0cf00d3343e505e445f982fc841fcc1387e54c0e11364c0ee199485d6064d0317833b410b853048f5a6020304a42170a6092a4c3c381cfc07ce07f701dc90aa4897a03af03ed80aa4b02e07efa9a1d14dc20fa44c5280b04c507b8181b4a02c131413a2080090774625826280a7c12f646cb2209c9a9415490ac00511050f81d7808008f2e47a321eb95304a80b0a1d041dd189606ca46cb233c80cf40d6706b502c7c5536081a44d70bf781fdeaa6107b9226280a5813a229f807ce0200a15490bc8aff742610396c0e9807684785a29ac0a24097a02d904d191bde8df246f9a36bc0db40db70376037181bac41fa1cfc040142a9217910a242fe342b4815a81d640ede47d9a163114d6097a02d901c314be890a646db83758a2f415490ee48a6b04bd01d797eec2dfd13149a1c7efc15490bc88bdf076583bad1fcc851259bb05c05f8b093a4473a9838b6f419e119f48cf2067dae09871781be8080285e444efa97982784116046f4501c6abc89885bd222c55f832b445461055257bc8bedc5f702f54072f03c791d360eef5ecd18e55f59040142f2215a40ad40ad6073983ac80f900fbb03ec2be2079fc3d190802855242f22be5d0984098604c381e111e0c878e4c730b2d00a6c045c04ef263811be48abe036d0371896341d797cacbb243b5410050bc8af7a42b4815a815ac0e7303c001f201f7607d857c40bb2476f415495bd22f7907e323eb90a22045c05b30bded2a44061c058ba97417374bd503ca439f97b3c89614c84867846792f3982f2211c50dc28dc646d781b680e200e2f06f906d6c13be98234306018382d5415490a222ecc03c30bd557a741791196c8c7a063d81fb91fcc87b247ffa5e0c225ea67d088e15b589620f5a9137a19e9664233c81af42cc5178d0d7a4f48ac8d97090bcdc5e728cf2033c0bcec596e0ee7077581dd00ee0876953822b54c5c6a042e03bb23b7d532ea1361db6acb51e4d0d7a03652f2c82a9213985e4e87d103ea03b6d5bd20fab429b098f45e56bca244662f1a085c0446112c07ca951197cc9792298495118b188897c2f1d1af486be46bf2b57019e40cf7033e019e00d8006b2036602f5d18e48638513702ff8180e062c031083fac5e008ff70773a1fb11ff487f047afa97cc5dd8045c02d88235c0fcc844615118471976d2bb745dd62eec177aa3f591fdc2a231631098f4225e5f4a1ffe0fde47f3a1fa508b82b4402d88baf1227ca9224c842c1e0aa485e4455d814d81ffe0fde47b323f9d08b808d715a209fbc0be0899a13f5042e110a811187e5415491dd6077043bb21dc51dac853616310ad1048e09b5b1511a8e75085c2c1e123e07865d930b8a4de50552573b2a639085c2e8e4294029b859da3fbe19948bb202e882d5d16142cee59688a76080084211197055247f901fb10fe08f5f5511825e92384154912f4b69e12748552465b2156815140a8b025323329175e19da08028dae037f010491374142a1bf48dfb46d7836c81c5e06f80dad84f08200a24e90aa488ef023c03add1d3c8eba43a8225e80a2224704ff68498873f03d191e1c0fb603af0ba14449c0fef56a9ae84971a83fb81e5c855242880a62d1fd62e7807f7aa88c4c7a17c8171f0fdf91378a6594c241d781cfc07ce07f52e6f82a9225e80a22a5621f6cb99211ce86e246d90387c166e8b364310817382f3831ca42882cde1e1c2e2f172f210b853042d4647ad040142a9217915c808a6b0c7283fb81e8c8f7247f583f59132e097a08df04d1913b4860a0da9840dc1fdeaced452b8b8480f828fdf48270a9682094104913ce08ba13e70fee171e8f2e96ae1b7996a98b8d41fd62e2147e523f591fde8b665ac3065a55452b24c33c4154914dc05341eef055257060b8485c522e2845370fef84452d4f970f213980a582e1f07f703f295acc3f5a0f40ad660f43211b42730fee079723fac0aa498e507a323f591fde8fdf44bd0a88c897c25e82a9419695ab82cd542390f4647eb2b1907f7c296d676c6e3955303d1a0d940d8728c50def46f9a36bc1b6e0dae0376037593744100111b688de421088ce82948a27824e2259c09602dde0aa48eeb03b521dc10eec85111426a10b8530494ee178e8c72431c2518852b222b20c5d0a5f59db06e85510a69f8dad9bde96b10c7282a9232d913e689fa45652279d0c5060361afc867c0366179e845d822e8240c10051274855242f2225e8237c2da716d403ffc1fbc8fe747b32aad508b805b1152d0a1c0225e88d70370a1b891b8c8daf06d901b680e14071006e501c241c3e06ea049b224dd47c82dae09032a0d50c140857048b025ac15f62d5e127484cc04cd015c80902895b16772d975aff055242f2232d90c400fda43f8a1ec108b8112f446b81b854fde0daf04fba1bf80ab4a1da0aa485e4465b231e818f607ee43d923f9931a8845c046b891c14fde06e146e3236bc0db406fe0391032bd15740abf0285213b04fd47bc454462d7303f523d69369088d7030c030d83e009b5344dd125d8897860a11eb684680f7a9b488200a24e911ce90850370a10491b5e047e374d0b6607f58b57d5ac23d1a52b218e20aa4851150970fef479722dfd6a9c35e91afc8cf2033e01b000d98518a1b8c908e162d083b09a90a5e59db0b6607a32b4442a9410b811162d4954c0aac300fd0b5160f3423d656a282df912c4307d28a425b80ab01387434821a4919e40cf7034c035e80d9406d0067b01b085a1a8c1f031c231c928c4138014ac8b499085c2cf60795a1e591e3c8f1f42d881170568a91765a360f2b43f703f680f4287ea567b284fc1f8ea88816878fde968c03cb959e63f2a16cc0feb5a2b060414950fee02a92b43c1e8c851114258fef85bf8b42c32d4b3c45a143cba0ccc32aa26d00638463924e0052b22cf64217084fc1fac840142a921eb91f948fdf47a32287c16cc21ec51038a9689cfc2f1d13aca19827cb213e509fa1b18c1f14628349280f89b442dfc5326a14f2a3f0cf603612cc68368a19e81b54054145ab0d7a46bda33c80cf40d36034f013c9630c154914d6097a4d0f0bc7432d2199818fe11530c6d0641241f06cc49a797eb824e24465478e8bab28a906904349233c819ee06ca036104464a31419e00d801368596b052e15a02853d284c92ff26d10f0e07f7a15490a6c0fee07db03d1958c83f5a0b7ca76a596a3cba4c84a77a284ca606127485e44273063940c380c37030c897084c3e261d07a721e381f560fff03ff03f180be0a6321502838bd0e32871a530da36bc0db40dba02d901b841bb606dc09e00985143141084465433c81af406ca4239040146d7036f8f70c35e90d7c8d7e4679033dc0cf8067803470343c283aaf7e178c85d055291521488ca1b01478e8cf20354ac709599a50750cf08cf64679033dc0d520d7a034902f190bc4849c432d217410f041648efa437e91bf68daf06d9036b81c5e06f8123a25ea822308a754c7a4f020a188aa624c2276a0cd018da08008bc742b302b382c0caf590a500aaf055382aac0a5c0a5f052d029585892b12a0db08db346d901b681bfc0df753bf226f54310bc746bd235ed0d7c8d7e4679019e819ee067c0348034d81a7e0d67035b01ae01aec06c0034a01ac80d8c06cc031c231bd183e05f203108b0b1179e2b08185d040042a922f1d57ec897b04bf813001cb40e9703bf01e000f100f1603c603bb91e36877c477b214041de68a9a026e028780aa4ac04523a236b91b668daf036d037bc1c1c0ddb07250276d27801267056522a1c0a3899de0aa48cb654f2aa7d01bde8df249e0036bc0db40e0a03920383c24ce266353f90bc745eba18000c02060215ec812710cb494f603340312809e229ea15f0812890b680b7642488255d113c075e534b090705d50b778200212714a0c2511446f2940425142e9c168c9717163d2a7115960acf81f9487da03c32bce8483012115b7caecd28a686be467b81a38578e125211ec128a120e090a56df040142a9215e8170e25d154400a1e91c2c84bc06d78881c565c239e08008bc744bf025fc1ddc8a1a139f2b40032d291804452890704850adbc178c85e242dc02e784d940cce031b231bd194e0c1f050b0285c0a182b8c15bea1d080ec2078a07dd83fc81fee07f043cc297cc1ebe87a443f6216c811ae045c022308a70238c3bfc0f9007d103ea03c991f2e8f9a43d521e794bda05b102230235c08b818d908e3075e073f03c381f6c0f2e42f2232d9088c2b65461f018804be00f874a5187b08200212711af486be4679033dc0cf00690034704f2440d41001178c85e2516a233c8173c0d1a04952a60d0d24a6ca067b818d918de8cf603610307c0a18081a447b83fb81fbe85b215a5071ac1e9ca2951fbd0552429b0acb50f82a9dc1fad111b54eb071a531c236e80db891d25662ab3c478f06d04f48aacb850d0acc5282606c04361233c819ee0d1a03492983850daa17888c865482730286826d0a60611646d6a541c3dba0800ab0f434821a4919e40cf7068d035680d600d7a067b024a90928ab0805e321789562c24b702c222c1d0832084e1035040045e3a10100bcc2b0b02c122e782b74ab485610078656090a1a54e50b6f44530a9a026e0a4f820022f1d0acc0ace0b050bc7432d292dc0b088b07431b22fa8285c840046bd235ed0d7c8cf2033d033dc0cf00d5b0347024a94c8204190add0bc7525b81611160eaae846038168556e42f1d0cb485844583a301c55b8867003172363919e40d1a06bd2983820022f1d0bc4a3c7101ea35e917ae884e067902b6898fc1ac91acc8cf7033e01af81a3ca9a227121afa0da48da7467b833ec0d7c0d1f54d10bb3171d040142f2232d916ac85a943180317c15ee0cca42f82550908248c4e0505022cc4fbc1005453818330da4237bd0df08df246d7836c80db40dae036f01bc01c4c2a9f0209211a0137408df4c658481909f045d6099883ba1034856c0b05095e094504004413820ac595c376d306686da038c913e92aa04a2849d21549150c099705652276d153c0a07140b84a6909faa73915f0a79553e80def488d23e486f7836cc0e32113e37bd055250782117048e008d604f38a1c926a28a8a140ba313c26a41549143ea06216bc0616530506ca46cba1b3119e40cf7033e01a400d1c0d7e14c185e293212983830b084fd35742738086808ae09ed0b8a485b041411f7055253190299c13bea68e09e10dae531b0db3822e2a48849d2154912bc0baa02532a57c2f0442341714a8c20d2086924679033dc1a340cf60a13092a8200a15490bc893c0425e01bb11bb686ee52fa036bc0db40db70370837e81b6606fc0238a11a42f1e8412426882b7c0be08af6162f05525420844bd278084bc06eda97d00db40db330c10c6e43652a8246cbc235cc65c1b8530708daf07179b5b85e3a3edc2212935817af0cf2067b81af916a49b28637c969d33041f8918541f5a0e748c2a1d1d0fcf42230f3382e124b78f74840083ce21e411ede983353b70c0617af0cf2067b819e0284c9aa6227c920837450c37089f218641c5e926106d79141897da9e682a9232d94b6a864406652153815948a360a4d040142f221bb11bb68daf036d037bc1b66071912e504f085e3a1b0024fe116c17af1f294d0905e442782277d280684ce04df120984f30a0f9118840083580b078223268289e0229d94c701fd044de2258031c231c90c42298714cba100109388bc7432d29b291af48d7b46bfa502019e4067a067d819e00d200d4f035c035d80d800d8e034a01ab00b68146214ac832dc44c406680334818b9180e0c06132202dd90944890a0485820690a98047a0559a255d0ebc0a5a044f015492f2a0fdf47b923d191fac87ce0797239f81fd4051205430265c4fde27ea449c1dda1af48cf20360226e91372853cbce4297c32a4297c655488bc5e3c247c0fe822581127089bc18e48fef432d219a02a3e89ba446e2f1a48d8127209cc270442df09bec0aa4a73a14b522e3c0e82076003c483e7c1f7407f803fd044254dcaa6fe4a09a29b80a58052a07b9aa5410aeca0501fd40f0e14a3a14a014bc052e0296014a93fec36bc0dfc14260b9c08b70543823f8257491c14fa0142628462f1e258c8b6650830b7e0fd1040142f2215a40ad4294c1e7f26f20f830c5702ba0b4686d906e2947e07d882f2232d90c3c062026a30400424e21549178e94130a188a0700944a825548b0a47c51f228c502f0a259c17561f4f467b833d81a6606b203610275909d49f604303026cc135e09b2040d21068131c107307b723b7d1cec075a03e503df90a689f962fd81f4a42002867519e4067806b382c7c518aa39e0802855242f22a2fd0ad2056a073983ac80f9028ff510485fb01f66a8dd1416014440b640ede47aba25e8111608d711028b1683ec2a3e41dbc855242888222d303c100109388bc75462817850962096714130a0783e9e89d642752124919ee0418067b034580d8480720bc2a7114312033dc43da8d3304eb213a9105c09b3103528c50200212710bc284b104b387d29503c06240fa7a867509248c72467b833c81b2c8d3306b3819e813ac8b1f06830106008ac87b65186196a15ee2d5e0cd0066a1358049b06394100512748552465b2144450c0a891453b829e81cdc075603e881f505124859e02d90a0b00f5488d7144c21bf91bfc8daf06d901b841c2c06d8038c0762c08e288e64459825e808248edb457b82e181634908d1f57050952e3a31581356063849bf84ea8dfa8f9a907d2a2101fd60fee03af017001cfc288543b92154912f40a6e3dfb1bf51fbf088b50990daf03708472847321b851b8c8daf036d038bc1c2e83e24be825fe16350c7a063d8caf82f2232d9187c062028af04014811093a83762a1ad1b5e08b3037088e78200a1bb11bb68daf036d01b841b6608e6423484128253222d8473c1d781fdc0feb073f0a1451f2e8b66142b8170076dc154912f4088b09632a10416fe3eae5098888b107d23f5916cca12e0b801dca508212c649e021bb11bb68daf036d038581b660719507506e146e3236bc0db40dae07178385c211a618213ac84ea44c782638982c24e90aa486e14371236bc1b6406ec06fd84754253415283e9e9f4a467b826bc1a6613aa503a34ce1e8c93df467921b185bf8f4e87b3a131813164c160d1c8cf73e9f0690467901b284eda31ca11ae11ca0aa48511045b09f3824e224ec129c27cf4294029780a5c052c029528088699a33dc1b2e4e021fd49ff6080285e442680267c0be084124246027192ddc1c84158e32be0f9c075e073f27f985bf07e9878701dc90f828b7e4faf0e4a4725a1b681b740db306ef26e886fd237ed1b5e0db2037601b892ed422bc4abc10050824a5ae111f055247e3a1e810fc8a0f703d623eb80b6208d704bd083c13f8e86e1488d245d87e523ed81fd60fee07f7a9bc87b9449792384459c370c504c41e6146842ed0175008008bc7432d2150843268bfe10cea33c80cf00cfe034201a400d4406a606a784f7c16fc0b7f05b582e9c0b6c0b6e13bc818e118e48c560302018b00c4206240333013a91a648d33433d033dc0d280d4b0fa7a2a380a988a3f029222899435a051a44aba1310131c089e040d21080085088be13c901d793c5c100512748552440f8226c0e64a0df0e610f0e0200a15490bc8a0e507f509da90ad20ad603ec23eb91f668f57479fa16c00a1c20954a100b3786cb2365d0d98867a067b819f00d280d3306ab8275909d4854242c1065a50ce832dd0bbc1001178e865a433c033f80d4406a603600518828ac05e145d3019c042ee8b6a05bf0170016d605b605b70332c0cd20624033307d3d17fc0604031602a380a9884ea451f814911a648a26433d028ac435a0d4b04aba1469113c082e02620206908400428445f20dd820022f1d12f6097e04bf839681d2e077e03c003c3c0f100f1603c6013a50d308d334679033dc0d2006be06cb818e118e48b7f078da9c7c0b803b3e09388552453709c3c0944a7144296014a81dec877c5379270e832d29c440cd01786093889673e9f270d05bf07829384214b00a540ef65379077c832d232dc0ba0054240dd040045e3a9be912fc097f137b84e98884a1ff114bc504e1974196a0fe89be20c4c336e1f369b8a0cb48d33467b81af81b2e84724dce13fb122ba42351c5e871946d781b680dd00ddb0dc72684836e26e1120ec3b992212852e282726de42970504c429e2f1a178ea26f031c231c94d948d7a435f2504d19e40cf7029501ae01aec06c00699818884d8c85b405eba2ea9117c50b832d438bc0e48108d2509040045e3a35e91af693d10679019e81a2e06b806bb01b001a5c05b4031102f5d21ce8c0606038100809102dda211a888b22df0aa6101da233869981ac813ac84ea50a18400820021a381a66092a424a2275909d484183dc5098e10350a5b239506e848f7817910dd08dd646eba6c491b5e0db706dd01c901be60e470933813c113bea22119650401495485e482002243c16de081a4415858182d914098200220ac2b747ef8200c8830200417914c70267d09a3288804efc37bd1be48daf036d01bb01b8c5f1612748552465b236b91b6686dc46d781b681b740e0e03908376c1c94071a025324f0024ce1b5b054d832b915948c9702a20cca824e29950094486904349233c819ee0d0b068d033d811bca5614a23049c532601789407a8d7e44af819f01a1e9446093884b104b3255782002125116eca64204238af385d50241cf96c49e4200410010928858444271e8a86eda1b681b660719123a1eec8717a1c651b5e06da03708376cbe2c2d99318414b8274410050aa485120223044f91c5e8719438d236bc0db40dba03708376c0db813c00473a42912ffc3a6d0c383b3a1d1e861c1cbd2617430e03cad36921e5a1fbc8fe749aba5e384732983811ac0f4e47f3a50212f1c10050aa485110473a2399116608cf08250b66058b238591c2e8daf036d01bb01b8c5f3a08b4104a1274908d4717a1c651b5e06da03708376c3fc488d6094d25e21275055247fd214d83cc415490ffc8a661f0f055247d5a29987bd410050bc8934644efa266809984a9e185613a22fd83f7a1c2c8e1746d781b680dd80dc6025324f010f0c4f0107841791196c8c7a063d86588679019e80d440d4b4b5305b248b1141e1c2d040142a9217910a24134644efa26f809bc542e0aa48a1f141f049242900ab38262051a83f323fe90c381e62127486ec0378812d8253424e90aa486ec0705012991536293e1bde8df346d7836dc0e480e4609338cae86d7236bc6dfc2f1d18de8bff18e50a270a3105d0178d250c024e22f1928b4895603472237919ee343a088c3cba26d086c046c3a33c819f60d1a067d0965411161dca0a5c964e37c624aa0b80092a439f010014b16847a2787074842971fda824e295e11af486be4679033dc0d2006c003470128926d0088b129da762d120e05c0120e8125114b495660938a53a12a5a9574094486904679034683b1685c006d9a4a89483a06da07250499c33ea044603c821e4514b4917a14ac0a5a1ecf0400424a224a90848888a4ab08a5a0ec5a9074088c1e424aa6762e4a2284944a070d0e85d518eb86d9a4a890db4064607250499c33ea254803b9222387974222d29dc17001754090702f12125116b60d1a4679034a81abc0d76126f811183c8c53f03b4c127126d086c04361233c819ee06a9036a01a480944a5200ec5a36b91b66a41d06d781b680e420e4a0933832cd18fc1eff46358335914fe3dca0cb49d8b46d9a4a89483a06da07250499c33ea20e903e0a1521270492804a1a86161f950b5f08dd05160a45049c45dd9458927e24a986bd235f919e4067c033c0343c0938846e446f2892512ac77da12be08bf1111092691641e1082cf1edf83fb01cf80aa4a4e244bd81d281df6077e078783c581ddc878245af030a848e88f1b46d9a14d82544a41d036d03bd91c940a5a093389181253493687e5417810cd42ace17540548112682ddd44f62bce16bc0c2a0613818440b8424a51264a3a581d540762074d28b450ecc8528052d091d1483a1d460aa4a4b5525c229bc1dfc07c603e803ea93c20a474429b01b01483a0cf203da21aa414b4683e0fb4049c52591e10824e21e4848fa86c0436128f1d19e40cf706bd01a48178c8baa28a924a71e5d088a0edd088a0ee519f50ef90fb707e5a442526b07842173e2f1a12de04b804b9091ec490c2498477522228799c127149220792079781cb81d34142548fb248e1246a22283a442228395492110d848cf70349022281db40ee6270f0eee44450ecf8200291f529f89e1044050203c220a1dba1e548f273c2106140309018581f9e073a03c103acd0eec768c200c27591a3c867c0d3508d741e1055245430265c51dc125128b404b10945064904858195109288da7467d8d1f868fa32a919f6369e0b80090b4453090b09291e0f08030c8a02680313c2ff46e391f2415e858d415494870179214dc0a6b1e6d0401449d215490898089b072f2399d0e60851004cb82a18c70415490bc88564056306e390dd88ddb46d781b681bde0721038c813c113be8cb251108cb39216a1590371c86ec46eda37791b5e06da06dd01c840e328f5e47e2126711ef08fa00bc886e8039088f9119668ddb46ef232280c8806da06dd01c64f87c36cd25fa8f7a0802893a42f2215a40ad40e73075901f201f5c8fbb07df03f19103c0bde03ca21ed94550058c470b21c311c348daf06db836e80dd80dea0392037581c8c06fa0dc70499c126c89374659a23f8147404a6424513668659a5dfcdc741b7020941c911c948e4b46d781b681b7406e806d9837791f2436bc0dd80e2f11ea0100512748936449ba23fc11fc50860bc88dae436e236bc1b740721038d088ac659c53f011163caa1bae8dba445b0552428907bd030cc1faa0aa48f3643ff03f791fce851208a9112f836021b0919e40cf706bd01a48bdac15490e8c0ecb03f721e690fd08fff4289186685e3a12e012e40973055704e1d0d2086924693233c819ee067c0341034ec1af406ca036a01b081a74234003ed04e0126d01e10060f88e79176e89fe47162efe0aa4877643b403bac0ee80ede077383b7d0ed28749076d839580ee08ed64223014d80a240b6645450bc7462502e7818de8bff05eba17d0455284f2462d88dbc0ee48f0e03af039f80f9c05524797229ac1fd40fb607e523fbd0aa48fdf47eb216c40a24503229f83cba0800849c45e3a8b1d18560c260308030a8462a896f025c025c812e60aae02ac08cec094486904348a1a4919e4067a067b81a080d2c0d3b035a01b500d180d77036108d0017ae8ace02b402028101e234345db8312819ac9a130320231d85b9a8ac10c92122208008bc744bf01300080847060800849c440b0205c11d408eb023b023b8100e04060a16044650d8086c14679019e80d040696069d835280da80d5f06bb88c6c0b748bbf464f8146018940b9e0265022b84f7c2e9c176e0af305bb23128193e335a0800849c432d28bad102c08170475023ac08ec08ee0403810182858111942f122f19371406c04360a175019e4067a034b034ec1a9406a903650357c1aee0d8f062501504199c0af30637a2dd90c5c86500559a146013fc04ca4553040045e3a8b900fb422df44bf01301154c34ed0d3c8cf2033d035ed16a41271178e8bd74a1601b090bc48bc6467b82ea80d2451521894335a0bc48baa0a2b0bc6820021271178e8816040b823a811d60bd74493a5c9036043aec4558226f27010dda46ef236c81b740e4f072598e78374237591b5e0db706d7037cca01c31fc5ebc1750191c065442dd26df036843018180e2dda08008bc74567015a05b944e109c3c19e80d3c0c4a28f30fc645c50ede839522e2874741d2117141d9a453808e64473a11a808d04c8630704b1a0dc28dc646d781b681b5c0e2f06f91bde8c19860e0278040aa45120edb077381da50ee2876a43b8253f0307044be1714088b079b23f9d1ecc8f4e47fd03eac1fbc98d9225f0c4a0bdc831bd17fe2f5e282a2f1e18ae0aee168d0552465b237bd1be48daf036d01c901c1e12673e27225f2f390bc7432d231c90c708668031101998178c8bd7435f2301819ee89820c4817b618e506d20ca506ca4366233c80cf80d7e02f122ea8a2b4890c178c979c06bd21af90c708cf2067b81b000d6488ca37101dca08008486025a2212c5bbc10010938889f04a7820690848249a421c05e246bd21af91afc8cf2067b819f00d8006b20366088c831c485411afc867c0366080fc63944e2889bc45083e542c1e180e0c0616e505e44d892191019147c3e0928a03d468d21a39175483b619e406900945041610350bfa321704ce04df05f089c021001093886ca46cd233c819f60678034813e485e3a196918e48638460382c1d0cd006b249a70bc68433949a826e0a4b84f389f39079886f4bcf42bdc08d24246211e239a08008bc743652365d19e40cf7033c01b001a6606b2109f813a9434a0bd744d9818181034856c20e71ee010350daf06d901bb00dc4878a369631ca12748b1b4853238591c2e88b606d781b680dd80dc6025322358473412890cd4096715670bc743eb0430128482f5e196c8dae46d9a36bc0db40dfa06fb8392813ce0cca431409f7860d05f082a80cca863921b290d988cf2033e0355c14fe06400559a61610a90515a14fe064006532472028d41b291b2e8cf2067b819e01a6609d64ffd04ea865b21c901c9c639e29b81b8a433a864e151e2ace0b602c5a1b5e68220800849c44a7811f011bc081a423304289037869083652365d19e40cf7033c034cc0d64857e0c4431ca178e86980365013a90c0818e2178e93874bb8a1a410c08839e0cb48cb7065d085dc18e486ca46cb2365d19e4067a067b819e00d200d2f06a78359c0d6c06b806bb01b001b3c0694069984e1c13ac84ea4fb022a9900b42f1d0cb486220334819a017ae86c04360a1b091b0e8cf2033d033dc19f60d27034c01aa40d500692067d0275909d4938710018ab38cf02856c27542df87e5c2a2825341001178e84c805f784df440d424e90aa4846a054f8129915142b2a421c178a0938865a4334019a818e486cc4bf2a19f01aae0d7e0f970ab38c1f86e282c222c1d109e041a10351efe08010bc7469981ab80d64211933c1065a45e3217891974049c432d284b119e4066803350515918e4896724d921130cb5040045e3a19690acc0ace03e3016050d6086b24679033dc0d2006be06cb84e1c285c31ca2826886b42250beb05eba1810180e1ee602b705818365210b8200235e928268cf241f3065a45d505f940cd031ca080285e44370a1b891b5e0db206d7037d81c5e0dfb02092279c0be088ba02688313c9fe42dfc7f7c10c898fc423458d415490f58850e0f4107da26d10d0b48e593f18955041282d881170239411008f2c33c819ee1456035f0bc68296014a87b3c33c80d3013aa12748552465b229e80f54879e49fe2143906a41549419ca0d242b002aec14dc0f4e47b3227e9412a8daf1bf50fef47f703fac41583f2a12748552476b21da90a1c209546d7837e813f48abe105c0142913948deb437b237b91b6406da06db837680de40dcf415d093a46ff237fd0e008db2036d036dc1bb40dce06f301299091c12da0aa48bb3104081eb91fac8fdf47a3214380b60209546d7837e81c3c0e2b071f01c8413f485d2055f8824916768ade02c4935386f501bf81394142a0802a08c0285227291bd4a0891bd70401437f237f91b5e0db20374038780db00937459da107820941549157c0ac60dc721bb11bb486ee46d7836c81b6e0dfa06f5837f80df809fa04e502798141e3cde19e41a620800855245e3a196912f6097e0260839681d2e077e03c001e201e2c0f1703c6017a013ac86984699234cd19e4067a067b836381a9606be05e3217850ccc0c4a02df028bc0ef08ef642e003b3d0a682040462d87ed41e148b7f05bf03c6d0f04897a3dfb0ba70c5d06680cb50cf70d8504944efa85e2820022f1d0d948d9646cba1b3119e4067a067b819f00cf00d170348034bc1a9e0d67035b01ae01aec06c006cf01a500d1c0d3306bf0275909d4910904bf07fb00e7c806611f6881a44c793d28ffb21fd81d76200342ed0100109388bc74a2b22e780a9405480259012c0163c05b4100222f28136e884f05a39f918f178bc78200212710bc28967025126d54103484180417095782002237908dc882e3e1d049c42f122f1912ce0ebb28ad0b660445824dd11ce9af50dd5065a465d8337c0ce40a97054b015240bc49fd10fed1fdf847322c6926464f02178e9fd405eba181813667f560800849c4475023ac09241d220b807eda08008bc745e51fce82002247c3f9409b742030213c084c7e4a178e860604d99fbb8200a421411cc86e146e3236bc0db406ec0375024d925b4091708250400424e27ed911d608ee0b7904883f250400424e22f1d0cb49f72453901f683f1486ca46cba1b313f008cf2067b819f00bcc067806a781ae01aec0d9e0699835f813ac84ea488481320103489ae026c0213c084c1f91466f819c80b6816f20938854c44b387cc10b680b7f032505bc85e3a196918e48638433887cd90cf406c1031101e185ebc1001178e86ca46cba33c819ee06c0069982f5d12fc275a1b5e0db2037601bc09bcc1001178e865a432e032e83e9e8cf7069981ac80d8409d64275212f83ec085660567041cc11161f5a09388bc7432d22f5d28260622063921b290d988cf2033e01a401aae0ab3433501508269a17860cb48d5606cb82acd0cd231ca178e94130884867b017ae8c46063921b291b2c8d974679019e819ee0d6706b5034cc163e09d645cf02fbc5954363c1a640d963e0909e713ef098a029f0a2f824e27c3412ce178a378c178a0912046c096d0aeb103505e443742375d1b5e0dba071781c901c8e1267065924c300c9817c215bc17c215ec17c2127486e146e3236bc0db406ec03750501425342b291516332a11e605180f751b870be1084a10350d7a435f235f919e40cf7033e036381a6606cc0275218e113fe18ba175e12da3dea55aa17541786086467720aa4851102d905031211a8c2f08de211a498d44648dadc16c80c38503215ee104a1bb686da06d981c6433e21b5b30670400441504c98517a146108301326080084ea441504e886d78df68213081a842d841289a604008f06a25b812de04b804b9025cc155c1ec0063921b2919e406900f68a1d10d0a410013d988409020503a18f4847b210e940efb07879387820027b091d5c07c604050203c802c7a510fa07a421f36040045e3a7a8d0818097e02600395c0e940f0f020201798270e8690467901a081a760d5a035a035e80d9409eb0637a1158173c0596459722cfc3cb02efe08009e99473783ab81014080f0802a33c80d680b9e34271e96474301d10f4841fd8f4a429183e247a410ec407f83c350cf20d211e8b474501d901f4c07fa3c350f9b3d13056c1035049c42a922f1d0cb49e2b42df0177817741e3545c782e581cfe0741075f01d800f120f9f07dd03b993c9c0c724637a307c18b60c5707af2287c3cae07fc45370798026d01e1005eba3cbd1f9685f1044504a0013be89bb25370bc74360233c81ab406b40d0582ca917ce0afe15b7111942e0830980d809a2106790682c16548d5a15b70bc743652365919e4067a069b01ad80d800d06034f035a83416059645952401508ac9e370279027ad17de0bd7462b815e0dc84316c118c2d2a3c580c7246cb219e81ad41a073c370bd74605818182de47888f0dc788d09388bc7432d217200b920b960ebe8bbf839f1e1b85e3a681d1ad69a21433e02f980dac335a1d76049c425121a410d2499ee4679033dc0d9406d4036115708c208bc78220010f02094100109389b914df9877d1102c08170475023ac3bf28aab02e002e78178e8bc646bda68d526ae867a05f31a2485cf01700124e8bc649a7068e8200212710aa48bc74ec4224f8127e0b9f0ecc2103012f6097e0260013041cb40e9703bf01e000f100f1603c601010101c05e602f405fb11af686be46bf219e819ee067c02a101a500d3c0d4b06ad835a80d9c0daa034001a380d8c06cc0a7b227ac19ac8c72462d81de1183e0ef34287076d01e368b86052f830ac18540adb05972253c114c087312550c9e0ece876801ddc8c2e42bf017083b420957444f07699085c092a452d0c868c1c060cc27806d1e0882087a082508f6190d052e030b1a008485892782a9214a014d40ef6447b0a2e8ec305fb13b288c1f26af0bc74bf626d30346a935745f382f980c280542345d04014221021ec209472b43b0a9c0b28a7049c45e3a19693aee85c805cb03c3c2212935746bda68d50cf40be706b50b2a820021271178e865a4e90a25f812fe04c0072b83bec0808080e02f3017a02fd88d7a46bda1af91afc8d7f4679019e819ee067c067d832dc173c0690069501ae01aec0d9e068301a280d3c0d5b06b5036a80d00068e069981b181a1e06cc0356053d909449479063922eac3a4e1d32078da2e1814be0c2a0e9c03359154c0907024a212d108c221ce0938865a466781900156688fb3a450c9e0617217083a541b4402cb216800b685f8a10dc0aff022b0b2e82970273d0c2c0436022b1b4582580927824e2196939a68a6f029c029c80a740736075583e780fa00fa60e6e03ea93a1c0792429706fdd23966fd23a108a560559a1ab119f60d7f28a707bc4e822307c26ae514e3a0207a9462d9cfd82a922a68143c04dc39f30c6f4366219f01afc514e0aa48bc74a29a35ed1afe9a3549aba19e819f605f4034f01ab013d61a0f479da29680f68899705430276d1bde8df246d781b680dd8072407078499c27802b2a14be0ab34dfa2355d19e4067c036001b30223231ca09388bc74e5b06d302fd88d7a46bda68d526ae8cf2033d02f2817ce0be6060f81850173c06900695035a8345c94f6425122ca9154c149202d017d887d725488d3ec100109388449044b8514d178e9a3545e502e78aab410010aa485280e4f2102408141ca20397214d81d1c9b8c38bd0b9e0d03a35a9340668860aa49c620e3406fd119e406900695034bc0d4c06c006cf0723439128efb03de26fdc0a621e4a0aa48f0f03e122998e26c12710aa484a245d585fb11af68d7e433d019f01b5406cc0639231bd18b60c5a062b82e7838e8877c4533014c4da0c1549346a911909b405ee50c940a7f0e35a14d8c7fc154930c48a671eef055247bda702c27108a6605c307e28e15071750fc49c0b05c313888dfa233c80cf006900695034bc0d4406a60360070d037f01c4d0e23a3ea9341e9119254b049c432d217200ff891094a909357824e21289175605480483012d1118e04620bf622f1d1afe9a35467d82f280d5809b60559a148914fe289a0800849c45e3a25fc09820efb0787812890a9009060a45049c42a9214d814d41c19477d83c3c1dec9bf44bf6233c81afe8690067d829fc094486ac36271c160e03a307cda4c10010f8c080a04078702c173c1a1342f0a1ad117560cf2200b0d7b433d02e781ad4684e178e9bf44679019e037f0079203c825fb136981a3549aba2e7814fe064205f39a2e8a131bf58d07a4da0952c504cbf6435e8bf642f1d0cb485e902f5018e818ec0c77032f032f80e880ec705e582f3819761b9f0dc11be2823d081a824e26ebd12760b9f37ad040142a921791143c04f044efa26ec1374542e174e05c00a29a5e701af486be4639233c819ee0d760363016e9185c890b029706f103e2435e936f816ea147e049c42e00514d2f380d7a435f235fd18de8cf2067b833ec18b6067806a781a380d58054c0a1302acd095024aa28a68d7a467901a401aec10c445d581700120e16ea0dd8129a0e020e0a028a05268200a111010fe104a09388b86052f8329d0da086d24679033dc0d2006be02f122f1917560b9f09450b9e36ef0c6f4a3d0b46849d250682a9468d5184c4d5e174e0b7f0bc50b8a1f950cb647238392cc2ac36e80e344236174e0b7e057386de516e48d7a46790d768294814f8559c2df8a16c148875346d1936da9a1346b5219e81af60d9605e3231c90b006db20f0c6d8e08008bc742b302b3834268d6a433d01ac416fc160a0fec1a1705e3a31c92f681b59430891cc84cd05f0883385e486d70412835a035e833e88afe178d04d804d7054c8200a179120e284f0440d830d8237817c236946c62347e165a184e13572fd9111c2a6d180c11bf0786367f0adb165d049c449d867d822b43c6d18563bba0aa49a18460f8690036289b3443b7229b814d607e246158f2782a926c6c365c1b2b4775229ac799c15490e548a6b0e5d05524d92229b814d60f2f03c903a68c43c15490e900769476d03b980a6c19d343bb23098d1ac30ac0c281b170d1a97ec82a923ba914dc3ffa0fec6c320a902ace0dd08dd746d7836e80e480e4725091af64308030ac184c1a36420022f1d0acc0e6f075701f181f6e1a13435a235a919e4067a06bd83658178c8c6f4328986b8d7a14a6836d0dc6820021271178e8d7a46bda1af91afc8d7f4679019e819ee067c067d819e019fc06900695034bc1a6c06b806bb01b001b3c067e068301a781ad40daa03400343c0d9806ac0d038684c18de9a0f0d1aa316c18b40c5702f88185017ce05f4027902ca9165c858e02d002cfc167c089e0bdca29ec154c0542053f81504356288070d56212890b7c04b442da02dc9121c192a080084564c5ca11b9080c10ea0800849c42a92201c104c0451025122578096885b4048706a4c0ed00ee70775839580ee80ede03a481da90ed28edf43bb2144029f864de0aa49a8103ad039d81e0c0fae03e501f980f5887a0479523db91efc8a1e0445025e809b80997240d088b0d39069f41fd669ae080285e442b4815a80f288f5743df2163133e68e1a46dd06fa8200a1791098409870777a3bc929fe63820aa485e4465b239f834c08c7b076583ffd0f3487b2450f98d482a9269650ec2079847fd23d7d143e65520f9c0552473f069451d3687504ccea287ccaf41549348c0f6647a723cd91f168a1e0c32a67cd12f404682361055247a321eb91e5c85100c94986585559a3e89b10d968d11219e81ad40daa0d0981fd8178e956b0a5322f1d1af48d7e4679019f00d8006cc34351a280595235a90cf40d7b088499c382c70674d1af6867a06d50cd688e5911986bd94a685e3a1ad11ad48cf2033d01b001b2c0bd7462b8c6f863921b310cf80d7e294d0ec72189040045e3a1598159e2caa0938865a429c029c8559c10011654882f0b2d072419950400424e21124112e165a0c28067a06cb0c72824e2352c1ab60d6a0367036a815b60cd6459724e04643411842374193097dc52d0637c1549143c655608028886021f04128cf5869088de113e8360233c80c48491a093888ab04a79263820021088108c05020292054c865b865a82002275909d088460435881a82002275909d489b304d902069131c3d9e284c275a08008c1f0a6d8670d26d086140360233c81ab406b40c34a319c173c15810a5a253742cb4154931d48c5b062b8319c271085be0cd3863d50be2187a4c7a066cd0a6c0a6b0a2987768cb383f180aa4878e07ff81ff81d9c0ffa07d583d990a24145333310400488ca1b0119e406b405cf053292b0214b44417952b8200a24e911de0478024d07498200a24e90aa48b9e02f0a5329167e089e0cc3a22681d1e8e564a95a25e8115408df4c6c87308200a65dc13be8def46f9236bc0db40dae037603718278011be046fa1dd908d013222a57040142f2226e8137605f0438ca1c690db40dba06ed81b702780041248de020982a561dda178e8c9e0c7aa2f9c17cc186b467901ad0173c52d20bc886e846eb236bc1b6e0e2f06f9817c11376277e09b8277e0800840142a92642810348876041306400326e8f5f4773a1e9131b2185044bd026ec13be8def46f9a36bc1b6e0dae06eb01049126e846804798237d113c20da325219344c6a879e8200a24e9322804124c96a60e0306663720aa48f3743b5226e8c8b410010802990a040d220983200191d43cf21ea930a08468092217e88200a1549322804124234010a81dac89df44bd128082f2236b90db892a246d7836e81bde071a04efa306c2f8410010804046205778121810ee042842de212d10a42136a115413da080085524294029980f2285480483029290968884a136d18f0178f18ec07952222c28a61da617ae8c2e4360233c86c54514ca7e417002f142e780bc28bab30d10676199504461e0d05120aa504014907063812090619e09e0941713e70e26436d0df28c6584a686f7a5fc06f9c3719304686da04dd940d8c2607aa82f2232d918f4151943d92196113740e46482489df89e0022d846fc1005127488b6025321bb11bb48ddb46d7836c80db40def06ff036cc082489ba0a9b84ee820021271178e8c570633862611af48d7b46bf233c80cf4067c033c01a401a5406c006b5036a81a1e06cc05eba5265173c04510a36822982f72881a42372128929240aa6021104b485e3a623817ae8be705f3061ad19e406b4036502e78bffc1b010d848cf2067b81a4830ac17f829270bc74c3121b0119e40d5a035a035e830f89869462b8319cc39c3f7918563cae178e983e4360233c81ab406b406bd02e780bc294b44ac08524917ce0596422a0adb8a5902e78a654520836042e9ca79c22cc20942d98a0642f1d18ac0c573037111909b40f368200a179120ea0b1b458d217c115be0afa08250cd64bfc8d968c29049c86652499c192c32ca08c21469094505e442f825619304a38be12748cb6453b829e81e4c8fab4c1c05dc9137409df4a338a0f8613818445ebc36c870fc4da0797412890ba0529a0bc48bc645d5945686e32608d2b6a86da04df940d82f221bb11bb697c446d781b681bde071902782277d133444fe08b854020dd897c446d7826e88d0417910dc28dc646d781b681c5e0df20bf385f085eba332c0be2181544dd026ecac341549196c89df46f7a36bc0dfc0724028522a7c665424e918cc0bb30235011a0094c95b50a9b222d811ce8df245b3a1b6871342f1d2b020c6f45952315c17ce2f5e0cf436aa1a1606b406bd0236d114c1487462b8319ca49436bc1b6e07240723129c85cf14a682f122eacbf2c263c5ebc1860a9b42668278451cc31c41b292f388cf228ad0907025a216e90a90192a22320caa4557946283611119825122eac2f14241c25a424e908b808b603f603e5c25341fc01f3407ea43f224f0096342d98473c5f207efc3f1d0fcc07ca2f8b0fd647f501f38278044be080286ec46eda36bc0db40def06d9950c8bc2a2e281dac88d70ee30bc74311055ac63942e78bce44e1c2f143118bb9c1001178e8d7a46bda1af919e4067a067b8359c0d800d0606b501ac8163e0bd746230309c15ae0b2b42c22209c22b418906394289c51741b290d988cf2033e01a401afc1387178d0fdf446b87ae85cf01890178c93500c6d093a42a9232d911ae05b20473a2af813e68a7a13cf0486096907e4446b87ac82a92159027808cae4a8306ec85e3a2e780c480bc646bd235f919e4067c036001b3017ae8c2718e50fee2edd0ab209c3a5c8031c410050bc896770aa6855a9082485be06d721b611b668daf06d901b681bde0dfa0389038f80e42071106ed81c381c9404f044efa54d8241c899704cd026ac0c1809be05ff0306c0c1c07860ba222d680b5c04714473211701f2e4f020fec174047c78332cb87c24e90aa48cb64b93a117008e288df42d8825b8157c13c0453d01ea91ed48f7a47cd227dd142e052905478316c0c420c6f4366229fc935c16402da80ccb2e3f0cf21a35090b067903468493c4b1c34845c350b3c170f43d523e5d142e0c5b0b8b053d89c4431981766096e04b9023991db68b8a16cf126706458cae849d232d92dce1707473585b8c73d43e6c2dd00bc74b6d85bc42de80bd74b7c216a90b6406220637a18d9142e0c270f590f5b43f52285c188c31be0d808cf206bd168085e3a2ac8270e8c6f431c21a490be40cf703610bd78b6e969e849d232d91d54075c466524f002b5c88df45d7822d825345b6c0c445b260d9486cc4679019f00d200d7e09c39680824e219690b9005c905cb03e7c1fae8bbf49e005559113c237e2d3c8f9b0b5fa3a7d0eb88a1702d5216c818e48c271d670bc74b58a25b815641387446fa31c90d20889e061382f9c19e416a1435a149485e3a5a011af48d7b4679019e81ace0d8e06b502c7c2cf68a1706392309c17ce148803f523f1d0b6416aa178e8bd7436021b050d848cf2033d033dc1af40d0a03500363c0d24069c07cd813c42d128c5b074f83d69270e4e220800967b450b85a0112de0aaa09c3a1401080c232a0bc48bc645d302e782b2e1faa196c87aa0317219b8665410051274855242f2232d90b980b9a05cd819900e800ebf03c403e780fb80ff604a501980198c15eb46f7a1be11be48df34abea36bc1b6406da06db818841b5c0dcb06fb01bf81c14070a03880389c0e3c0720036f037ec1c7e0e260715039180824882604598133008e288df45ad025b80ac8055c055f025e813e68ee744f3a58282b1695f842f6017c42b5485fa05fb016c80b7c0cae441fa1f9911e616180b14231580b588b7a15f7040045e3a31bd0c6c8aaf030882f5d0d808d874679033ec1a340cfa0493a24a90844206a08008bc743652365d19e40cf7033c01b000d64081a45eba10c40c220576160f05e445d98313c0b340b660ac3220fd1376050a460b0305c19648cae4645a1719146e0b7b4293091a82f2231981766158b45b3a17b02b5485fa031882e1c195c850a426e064e8200a179109e089df4a9b04839099809ab04df018300c1c0c1b07afa10491f0c8a170547836b90db08db346d7836c80db40dfa039081c441bee05ac04f381fc116b60c5b0ae1211700fd886240637a1b2919e40d36069f955782a92237d12dc0564055f032c913ee85be0310831bd0d988ba7033e13448200a1b851b8c8daf036d036b81be454320bc8958b0acba18304efc10050aa485e442f602668209004f04209237c91be6957d445981b681b6e05fa06e30391811be85641967040142f2256192b1604f044efa13300c1c041242d621b611b641c4618cc06f84abea36c81c7618a60bc8920e02f8213c1233c38be1af406ca02f0a2cfc637c10051bde86f846f9236bc1b6406da06d7037ec1b8c0412445981330a8ec2f1d18de8c5705cf02f5d17cc335a080285e4465b2553408248dae46d7837bc1c7c072102782277d241c899704cd0306c2544865843308c8b8278850185e3a35e91af68cf2033d01b001ad40bd746230596849d232d9116604cc027821be12a668db2053b029e81bf627ce080284ee4266010491b5c86d846d7836c80dc20dfe046fa13e0507c13c113be89bb241d040146f7a37c91b5e06da06d701bb01b8c547222328c260360233c81ab406b4056d8b2a82cb24d886bdc11187d744465170c06c049578bc68a848552820924f001166237e080285e4465b231e818f607a6432c21c851c8c8daf06db836b81be6138b0825041244cf05f084fd22af846fc11183ad436bc390c15490f48079e03b521e98a7bc4f0046fc1549143c05101e6f044604450edf82a9229ac0a621db212f44a521afc867c03661480824e22f1d0bc28b9f025121a410d2286924679019e819ee0d8a0365035b80d840c6f488c817c8164c0c2e43008b4684dd041284178adb86d90dfb85e3a1844184e0bd74360233c81af406ca0a402319ca5ec27dd0ab414261af48d7e4679019f00d98527a0bc28bab059f816590d688d6a46b5a33c80cf4067c03480362c0dac51e2178e8c2705eba1b0119e406b405cf02f1915fc05e1459f8b2a824e21a40173c05e145d582cfc09448b2a4255035ad19ac867c0dad0ba70bc308774201087682a921370153409df4a33850886b381ad80d800b1e28e7085f10350bc7462b8319c17ae8be705cf0b2e85cf05e1824e22f1d17560b3f025121a4919ee06c205eba2f9c173c2caa0938947f45d5812890d208cf2036501890637c17850b280b270637a2d2928a41b2a0a8227ae093884a24a2b0150828e42f1a28cc2f1e178e8c67066b2194417cc30ba0800849c4230011849ff416880ba01786233c1bfa0b488c6f4300817c85ebc2f1d0c708c72462b9422849d2154912ee04ac126f049c45e3212a4495414243d8412710d2005d0094505c0285b0cf20d6d0401449d238590e188daf06db836b80dd80dd608ab04128200a24e917660dae037601bc41c5c04124253210b00af80af702ec04b689c1867885bf87fe8200a2b7c08380b1b449ba1c311b6e375a27064f7e1c2c911a08250668178d0ba70bc50d7a46bf233c80cf806c003661418895c0400825124018361418b00c442f5e22aa104a1b5e387a1c3c91642781040044330217840d412e812ee129a22324e021bf68db20df1060103000b7786bd233c80d80136827f10494467b868e86f909df82a922e2812f4109f27290d7e433e01b309c0423f849bc25a849b4100509e089df44cd8137820941289113e206a271a154a08028887043f041285e3a1af91afc8cf7033e034cc0d984faa178e8d0e4344233dc19f60d3306cd013a913ac8c72431c2181017d62f5e0d10046e446f2114008a44d6a08008bc7433c01b0027008d97467b834cc13ac84ea44c581318103489b317af0d7a46bf233c80cf806c0036604da09c04311c4f7c128908f424aa0b8024aa08248469057b85aa840d224280b801252127493b10aa5093a42a924ebd08d20af702d521c410e228daf06d901b841bb4102a44bb012f0253410051274855249cf040a912ec04bc0990812990dd88ddb46d781b681c3c0db3059ba2b7c209410050dc286e246d7836c81b5c0e1f020922b7c08b42cde08029085085a04128200a15490838083b027e215784fb4133027842bac583c4734583c2e785e34127112de04b809450690467901b289c04253c517431286394365d19ee34ce109e41ce0a7c098a09bc0ab3825704a68354a355919e40cf70360034cc26d013a2195493541b2f0cf20d530b1e0b490cf2033d034d80d3c04f213d50bc7430912db82a9213c113bc8a1e1397067a1ad50d7a46bda33c80cf40d6706b502c7c2cb41289117e206a255e1b021af492ae1afd09460ba50cf70da50c8b1967124513df13470aa506cc433e0d7e867b86be85d504a28274221184eb415490a220512134f0a8a13ef0552428904f086bf05e28679034fc50342c6d1b5e385a0802893a42f2232d918f40c7b031f03ffd1eec8f8a4999024d925d224de08028552437421ba51bae8daf06d9036e81b5c0704072381049195e88ff055f851e8931108d841304128200a409049d419e040d424d910b686e846d78dbe8200a1791211488e646d7837191c5e06da02f821ba81c2e0bf2049b210b058b432d924ce0cb346592321c192e332a23981b4208008bc744d90136017ae881a46c3a33ec67d41b681c94499e0bc886dc4973036e80e3417c208008bc7440d219e119f48cf2067d833fc0d300d87043902f5d098c275a091408fe047f9022865b236b91b6692a246d781b68192e0721072503329190e32ce0c282f5e12748936449ba122808fc129a0dd024da248a34ca12748cb6424b023fc08fc0514025322939096c8ce6193704ea495b04e8867906ca85b301170473c16c811ae239a080089720559a1aa51aac8cf2067b819e01a6604ea4218010d040d420a840d4179118cc05f0461da38bd1b5e38ea19e435ea19e4067c036001b308aa436e836e41338133605f044df841286aba31c90cf81b321b5c8db346d781b680e420e4a09338cb28200a1791252885f0442b838bd22da24da080285e4494002e2809e091bc02f82267817f4041246d7236cd1b5e06da03908392824ce32ce082488b2094d08b313e70b8a237d0bc7469f81b0017ae8bff030105018218821a840d42f1d0d5286aa4679019e80d800d06034f02f5d115c0c4713dd06cc4559a19f06abc129908d445d60aa48cb64677833b8665413245174407c38cc17910be091f024bb0daf0dc3093a42a9217910be0920e438c21c6508d00db2036d0237d1bfc0ddb045b013e08b8c24e90aa48a0e023502b29094c891e04ad049883650c72833d069e88cf84128603062e849d215490bc88cb645d981b850dc48dc646d7836c80db406ec0378837d81c5e0724036f037ec1be407140278218280be08c3605f9017e0107e89fa44fb2125808fc055a05458279d094c8b8b466521410908c1b6838cc24e90aa486e14371236bc1b6406ec06fd81299151427ce175c12da0da046f60c902f5e080285e4426602668082485f0436e236e838d4100512748c6605d9827691bde86f846f9236bc1b6406da06d7036f80dd806fe036f01bc01b8c0e2608f28104908d047ba0dc28daf1c5f08df447324751116c045c025322d9d091205a610b70401449d2154918cc0bb304598445911be88e7420f0235c08d40b67425322ccc151412ba151427ea12748552446fa1429116c0a9e094d0402115d0cf70d650bd7467906c08655228bd0da2867a1a970400440d210e10cf08cf219ff09ea44f5a312c457445988d84192432a4100512748e2f438ca1c691b5e06da06dd01b840dd00ddb036e11a48200a24e91bde8df246f9a36bc0db40db706d701bb01b8c0dd60209224d9126e841c230d0def13bf0dae46d78def84f5a31c90d3c867a1b2d06a646790d4a867906d082532279d0ddc8db70df90401449d238bd0e32871a46d781b681b7406e103740376c0db8444208fc442e080285e4437421ba50dd48daf06d901b681b5c06ec071781b781b8c041242f822fc888b424e90aa486ec037f01299153c283e126e8e2f46d786e88316018e10a0286ca46790d3f86d786fe86f7a41951b5e1bb2127489ba02340277d11be913e445b038bd0e328daf036d01ba01bb60936424484a688900bc7862b8bd78200a1b851b8c901e46d781b681b5c0e2f0375037c8227c0936449ba277d107608570825113b178f0def13b50c8f17af09bf0be105e4461b818642f841611160e8ada05750bd7820022f1d0b088b0748968301c10348ada17af05b120550b1e168f0bc7433c233e919e40cfb035801b281b0e0b07431c231c9180e0bea17af063846392315c188c2f5e1374277e0dc28daf1b5d0bc74308030985ebc24e91166083f446fa11f808d4129a126c89374209211f8116604a644b508df824e219690b9005c90bc3040045e3a22281116100e450d042f421c2081a433c233d919f48cf2067b833ec0d2c0698035801b280d240d8708602431016bc0616031c231c921ce8bea05bf058485e3a2f5d0c0804e94275214b04cb41001178e888a044584039217a081a433c233d919f48cf2067b833ec1ab406b0036501a481b0e10c045af018580c708c72483b8311c21880bd74603815b8839c12710cb4865e065f04a2824e23f2c0f92128a08008bc742b302b380f8c07d64802a41cd19e41ac2080290a9049ba1ba91bac86da06db837180e1808e7441d0b1b8200a1070083c08e748478b1b849d2239d11cc88b7046784a68200a4250126c86ea46eb21b681b6e0dc603860239910ac2c6a0802842902160239916348dc6436d0e1782f221868185e17c2080286e1037402399085224da1b5c8db346d781b680dc206e806ed824d9126e893a4473a23990958096a094d05ae06258c7285b302b7858dc2d780c2c2c1a080285e4482ba36bc1b5c06ec07178104920ca04f0461b018602f84100512748df246f9a1b681b6e0dc606eb024d9126e842902448237d0958129a080286e806f7824d909e089da430c0215c2090104a122e04de049b227691bac8db71be705e446d721b711b5e0dba06f781c6809e08c360be1040146d7037d80dfc041244f30138008d0283e08b408ff0819893785750b0782f221ba10dd28daf06d9038bc0dbc05f042b8883f8200a24e911cc88e742348235808b408b70209212991b6686da1bb705e44370a37191b5e06da0717837c809e089da4305030dc2f841791196c861e0310013e87a54100109388792079383cbc103484a2467b233dc34941001093886780348020691f6e128a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19126 23221 == neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19126 23221 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 106, 113, 125, 128, 145, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b106
