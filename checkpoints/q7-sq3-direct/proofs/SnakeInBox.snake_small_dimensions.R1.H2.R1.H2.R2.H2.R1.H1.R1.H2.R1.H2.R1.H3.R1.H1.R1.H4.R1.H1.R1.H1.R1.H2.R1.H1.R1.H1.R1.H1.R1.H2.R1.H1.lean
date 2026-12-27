import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 4496384003) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92919001325703))) (.fork (leaf 92919001325701) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 1187857) (leaf 9346855575561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143082831885) (leaf 26939175854093)) (.fork (leaf 18143082831881) (.fork (leaf 26939175854089) (leaf 26939175837705)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 118209782210711)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31338833174565) (leaf 89462576903014139050622984)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402121) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 103915996881045) (leaf 134702859460757)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225))) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042086981) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 137221566956385805480247430))) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425)))))) (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 43435743043599) (leaf 61029271330891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104534031) (leaf 100949364644900102929465414)) (.fork (leaf 1712209) (.fork (leaf 44535523155985) (leaf 44535388905489)))) (.fork (.fork (leaf 140243660158007591654981776) (leaf 140244250453817950360633488)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 51132995624981) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))) (.fork (leaf 122609976631447) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 123709622509721)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364353055) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579551)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179297) (.fork (leaf 123710025113761) (leaf 123709890961617))) (.fork (leaf 123709890961569) (.fork (leaf 123709890896033) (leaf 123709622460577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507192074417)))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607261)) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4358445) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4358455)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4325697) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4243795) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4211071) (leaf 4260223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4227457)) (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489633) (leaf 4424101)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4489663) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4473317))) (.fork (leaf 4407783) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 38924746820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934)))) (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 40401535092) (.fork (leaf 5538369) (leaf 46176444995))))) (.fork (.fork (.fork (leaf 5702213) (leaf 46981849669)) (.fork (leaf 5784249) (.fork (leaf 5817021) (leaf 48189956681)))) (.fork (.fork (leaf 5898951) (.fork (leaf 48458424905) (leaf 48995361355))) (.fork (leaf 49129595467) (.fork (leaf 49263829579) (leaf 49800766029)))))) (.fork (.fork (.fork (.fork (leaf 6079197) (leaf 6095583)) (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057)))) (.fork (.fork (leaf 51277341265) (.fork (leaf 6259443) (leaf 6324987))) (.fork (leaf 51948511827) (.fork (leaf 6341373) (leaf 6267475))))) (.fork (.fork (.fork (leaf 6406917) (leaf 6423303)) (.fork (leaf 6488847) (.fork (leaf 53290852951) (leaf 6505233)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6595163))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xc0ca0526452721ff81ffc0fff7042982441f6c0fb7039481ca81d1e0748076f81dc01eb40f7607bb81f301f3407d607d703e9d0eb2e07e44fd0296cc130e09b429d0b4699eae850207952e4d1174c0ac71f5b4cd0852721ff8c10b8122149c87fe16d883ffdc10a58fa67d5ad1a829321ff8c10a5c3144df0296cbfb40729074783b7c1eec07ccc08f07fe07ff03d3d0f58dfda7036226fae18c29390ffc0ffe303283ed80e90077007bb81f581f4e87597038814267efd81a11ffe864c168d22b1ee9242939bfb48ca704df5c8c83ff181940fad818e149c84e5bfb507fe07db03edc1eb40f9a07d701499149c87fe148d21969196c0690302601df9138e58fa44df814c00f14e00a301425336ffbc1499149c87fe02700b6c6cad41499149c87fe07ff024bcb86289be04df813800a6005292fed01e290efc8fb607db81ca80e90077007ad03ddc1f3407d607d703e9dc0146028701283ca9141c042c9fbf07fe168d180583ee410b0149c87fe27efa14141e7c8afe15b0951a9198c86664655032d80cf40d36bd630a4e428514315109e363646a7035d82a6807fe021601d65161cfec20a4c8a4e43ff02e98bfec5b9f42980296cbfee07dc42850b68da18a8de64216035380eb2893705872d53af1a0fff8293229390ffc0fff4326014e05a34cf574707a1c251a8e0d4e06c381a98158e5fe344278af809ebd3f7e0a4c87fe27c1a27fc0a040f3e4795212e412b6263a0a4c8ffe07ffb7a24bd3e892f2e18a26fc09c004e10298014a414ae0a5b2fce01f481f4c07d407d501c901d0c0ed703b603d3c0f6c0f6e07c783c3d0ef8dfb9568d22b1c085953d21ffc5f9907d5b7ed1174d7b52149c8ffe07ffadc210a0a0a0e079d23c99158c541f6b46a195119568cae432d232a80cac0caf065b034bc19ec0d3a034802bfaf5142939194e2b2ebf315234149d0a4e47ffb7e2117d4074a03b901eb81ef407ce07d797b581f76850a0563010b0a08f534208028fff6fbc21044088a0732039d039e80e820746074703a58bef45ed51d350a4e42ee5677af9f97dbcbee68ec703b55f6bad8723b6c0f5407cabe950731039e01d14a46e1d3208028a4e42d2b7d3d127404a10251025180e2a076403b303b580edc0ede077303ba91d74875e42ee0142828a4110f4362a35384fac85622140a10b2823d7d290eca0edb03ae348f43ba42939b61c8bba03dc01f6072e487da42b10142808585047a9390fff6f9ba1c400e28071c071f039181c9f7b4608008a4e42d237b3d1274049e049f012800e600762076301d940ed00769076d03b6c0ee20ebb43ae37ad8be2835544507014141d7c87606f758237d085805821809023d9117408d64a5409eb846fa3ffd174c14c54378a1bc91bcc8de74563810b00b040d470352835380d500d87036481b401b5e0ddb06af81ad00d980da706bb01c241b3e5eaf075f2c048bdb00ece6f7122c1848848bde295601d81674488ba047b23339199e866a465501958196c0678067b034ed9d6c100508e08a4e6cb181d810a0a2e24530821244108e119a7d60a9dc45f50fff4563dece87ffa2b1c08595136158e042ca8e92243bd9b042c9f55042c2f612100111be880f02230223811dc08ef03a201d26c974237d189eab352f5921620162c0f6703e483e6c11ce08eb03155bd68527229bc6d26c94e2a6953e5a8f10afe2f50d8ea823822939141c23022a1d2256c145c04e805230a55d09e2848445e7d2289f3921844117f53e20a4c8a4e47ff03abc1d560e9b03a9039780e22075a075723a9c194e58ae44df8138009c20a5f02980295c14b65de1bc4d08cf04bf81499149c8ffe2f3b979a11c3e0e87465397231137e04e0052f814c014ae0a5b2ef0de108293229391ffc0e5703b903ea9194e5c8c44df8138014be0530052b8296cbbc378a2149c862847ff179590a700ca7064f019401f4c072503b601ea01edc07c80637a1c251a9c2c716ef905266f27a26fcbca2ab2ebc670ffe03925e4eae46572a8293229391ffc0fff6f1981f481f4c07d4074303b5c0ed80f4f03db03db81f1e572a4787a142409c00530052d81df1a5408ba602ee03ead158f3e0e0a4c8a4e449b9723109c00a5f02980295c14b65de12e2e03ffd158f7866149c8e5f075b01d600e9c0754038903add1d3c8e9f4285017706d26d29a149c89372f081781d0e500e5a038b238b97c83741208028411020903a381d2e0e9a439a239ad0bb95c1e149c85a54314377f50b7205ba02fc017e41f76d7a5b10b5df843b303d180f6807b8b6270a4e4284977cd1dd48b0ead570fff6ef122bdca60e0b0e2b1daafd90f18878043a601f681efe054229502a4690a900ba6af1d5809a10b04004527216911ffeddb14204024e8093c04a0038a01cc81d8c076503b483b6c0ee40e9b475da1d71126e5707428496c0d174c14c55638a2bdc160e05850378a35381d9c8ac72af4a351c1b2c06d902a10213c1b0e563c42f815a4c0a900ebe455322ffc53b8275e080085a46ec9a29dc0a780a7a053d838f81cee0e7a03b301e841e8c0f6703da01ee01ef40ea74783a1de1b60cdb0d112195c1d0b0a561145d301ec9110e5642154d0a4e47ffb7290baf25d5e450b81c700e740ec703d101e980f540f5b03d701d490f048eee449b8890cae0edb0345d302bdc0b0a07a45263d64a82d22313d1ffe8bba05dd82ef81c9e074403a301db81eac07b907cb03ebc1d5e93cf112196c0d15ee05852b08a3e195234888702a1019514e122aea149c8fff6ea5039a81e2c0f060735838b81e1c0f1703af03a7d126e5b03457b82b1cba02a91a432d28bb6c67c100111be8a4e5121974c5088a04460447011200e200731039c81cf00e80074503a481d281cbc8e67449b96c0d15ee0b0702c296426b1e42939ba440efe039a03bfc1d740ef7077781c581d3c89372d81b74055234a2ee9f07047045273744514de0937024c824d81cbe0eb603ac01d380ea80756075301c480908c94ea5415ce92e809743517d531dab0125d0a03ad4c76852721424ba084c764773172beb1a4100508e0881fb96d0af72e7e973dd0fb131da17d40eb642c281f19498e4fad7d095ceb42c29595ca9de868e4655033ec576adcec2b08b53e4767d53e47b341d380ea956b20852291a432a232ad195c8658432d232a80cac0caf032c832d819f60d2f0331034581a740d0e03481730c72e45cab0200a11c1b12e5cc62e63a104008620432043302418120e3e41b9615634a9df0e5a074b9596075b5730517d50adab9788715073301d39b9570c1ab974075aa9df0a4e4284972acb95f0ada08200431021902198120c09072a775373839603a581ebc0f9ea21105a44627a2bdcb94a8beb02fb06218a66be7e852723ffd161e0e4603a081da81e9c0f6a03e481f281f3607ce0755a1e191dec89372b83b6c0d174c0af72abfa1508158e24c72da908df45272313d0ffc0fff491297179161e058802c502c580e420e46073f81d040ed0076a07a703d9c1ed407c903e501f3811ce08eb031503aad126e5b03457b955fd161c054203e822b1caafa8429042b04019195406800687834a80ab88ab76e16a362ade221e86e29c24e81c4c0714039903b180ed20772074db4c2ad81c237d149c8fff6de22285c1c6c071c039c01ce80ec40ec703d101e980f5207aa07ad81eb811cc08ea03a9224dcb6068af702c282c380f4887b04563955f50a840429148d221582db4401a0a4c88cf0497810b2e1543ffd0a8805fe15af0526452721ff81ffc5c15039483a3c1dbe07ac03e603e9db8368538168d214127efc1499149cdbc4453713f7d0a08e662080088df452723ff8b810880e023c011e40e488726072b0329c09cb6c06149c8c4f47ff1700118b6062e03e92329edf943ff8b7f207d4074303b5c1e9e07b67bcb0a4e465396fbc11be8a4e6df8a23b809cb6f12566a1225b78908df45272313d0b100589058b039181cfe076803b503d9c0f940f9b03e70239c11d6062a0272953a4b7aa0fff456388bac49b853c1421d2bc582d223ffd158e058229b5ae84445d6234f4655010e819be068012350e7dd29e405a609e2898782d22313d0ffc5b9f45ad02d6c17740bbb05df01c981c9e074403a301db81eac07b907cb01f591f5e5bae42160890e6e743ffd1d5e93cf2d81a2bdc0b0a0f86456381508ac22a91a432a232a80d00087f15750a4e42d22313d0ffc5b5a42d702d7817d40beb02fb02fb81cac072c03a483a581dcc0f5e07bd83e780fb00fb66dc322bdcb1dc5b040eb508df4293229391ffedb6103ad224dcb606d587458702b1caafa854207dd22158523486544655a32b9195406560657832fc1a1e0d2f068b019a015ae856c458f0229d11ec85020311215440ae8891f15cd05264467824bcb1dcd65e07dd2890ec6bc10010a4c85a443ff03ffdb6028a77029e029e814f6053e05af838ec1c7c0e77073d01d981e8c07b403dc03dd91ef404062d8696c4db67a892f0563010b297c429391ffe8ea76d83224dc0b0a07b245639584510b40509043b8237d189e8fff6d8d221acac925b23047b2fabd0d008caa033081a281a6f6c6e189e8ccf433521958196c0662068b034ec81ba317a0ef0843c043f83c1d6aa8d64205d30aa687bf36c3c1d4e8b0eb60d097f021653c1829322bdcb60c892f021603ffd158d4f96149c8ea7449b959610ac53cc608008a4e42d221ff8b2b4893a024f024f8127e04a0071301c500e600732076301d940ed20edb076fa1dc8080a0b572d1fa1588b4908c3a04bf96b8515ee0582074da24de8edc237d0a4c8a4e4627b6b0d13f405090507014141d368ebe43b0224bc0858301219d1222e811ec8cce4667a19a919540656065b019e019ec0d3b1c0e03179144f3a8e0a4cda9c449781410085808df47ffa152008780877075db6abd10d4086b047b21d71199cd2a0465502e989c3c237d088894db065d232ed0cbc8caa032b032bc199c0ceb0332033f811ec88d749cca1218174c099ab31d0a4e47ffa3a6d126e4efe459d81614abd88ece4427815200a84087f046fa11c1149c843c075dab1c51a9c0d7606c7836680db20709070d0110810de08772d3722e9817bc0aa6467da19f91954065606670335c11ec84850a5b012111d7c8a462a1d39738293218a163ec2ac303ae231bd0c705a6244ff814080ec0cef01d7d052645273694919540cea06978266913368511052d02f1814ec8c7f429002fdc50201d82189e8661033d01a281a6e0c5e430702ca87038046015d507744527225fc0a145394421603a6da61409379dfd05266d031680513f40a562d05168dd085953b2149c8fff455703a6db40489372b2702c38160e530a476722b1c0a8407e16ae1a213cb3348ba60a62a2ed80de28de646f3a351c1a9c06a80364836dc1bfc0d8f036f0367c0a8c055607dfb672c0a900aa6433f2195819d6099a03ae210f0ac783aee0a4c8a06050394c2ad0142bdcb404d65b057f0774ab2c0e9b846fa1499149c8fff4557166541d3689372b2c35938161c0b07298523b39158e054203f0b570d109e085a028496669174c14c545db01bc51bcc8de746a3835380d5006c906db837f81b1e06de06cf815180aac0fbf6ce593ab5ac78075c42a4021dc154c8cfb433f232a80cac0cce06758a49847b43ffd10ce086b03ae358f0132e07de671703f391d7c89cf060b82ffc1f7c87e647e7a3fec0fd28ffa07eb23fdc0fd887f903f723fb80fe08fea03f923f981fce87f403f883fad0fec0fde03fc23f680ff48ff603f021ff00ab4055903f223f1917b60b3603f2a2afc7e3d3ab558e28d4e036c8377abd0c14991ffe892f0563810b0b2c0595bb31b52a00eb9086f043b810f01d76d98145d316610456c9389199d065e4657833f959b4237d149c99da0a9a165a808888cba465da19791954065606578333819d60664047b2235d090c301204cd03af90eb88a0e6aa90a4e47ffa219c10d6075c5aaa34f1dba1422fcb18c94a811ad08df4338a4f5d0cb2091e285f0857281d2b2e02002237d0a4c87fe2c7d21114088c088e022401c400e620739039e01d000e8a0e8f43a516448b25885622c98224bc0858592e2a76011a1a7288cc64332a32a80cb2068e0338833fc29e4057e02d222aa91556b79316e605b0852735ffc72f410b00b0558ae0a4cd9134467824bc085854ec0234233190cca8caa032c81a380ce2591403a634e51406c14f22120a29390a0c05080737af9c439b4160ab18d596072f42bdcb2120fff456383ffdb2000e5e6b1002c3ac81c3ffd0ac45900072f22c380b0a074c439f2150ab0bc1499125e042c2b1581d310b094d120a4cd8ae4497963b5b1dc8fff4563810b0ad424ff542a10a548e9ad63ac7ffc3ffdb1d20ac6ad490afeb1a50fff457b96385b1a80fff67fb02b1c08585e961ffed8b76c6ca2b1c0858566603ed21611136d634c085953b60b08042c101b2299856356a19121d6a1ac6795a3456c363160ca88cae432d232a8195e0cb60697834e80d2158ca0c229c3ab17a8caa0667034dc568294ba0333350e5f3f433181a5e2b414335232d81a7758ca0ffc0fff4563810b0accc3e6d03ee2b7250b093ec2149c87fe07ffa10f0b1320fb7039501d200ee00f5a07bb83e681f5c0759449b96271161c57a20fb9566242b10409a7b0d5ebcaf47625a0e2b5cba149c85a5431423ffd158e3eb604bf962110b7205ba02fc017e41cb40e97075b23eed126e0509838f58092c40a1c56b55c237d08e08526452721691189e8fff69e0a213c5234885602148195119568cae432c232a80cac0caf032c8335819b40cea0331034580d2406680673834e81a1c1753026515ff90aa405502c1c8397c0ea80756075301c481d6e8e9f428501770acb6a97d46a7035d81b1e0d9a0a9a0c004a410899604358a20c10de0877062f223d9090a0514024229405148c0bc704dba26ed0b60861204b394188200a237d08e08526452721691189e862847ffa24dc0a1257b12bdfa1040120c08fe071721cb90bb8506644358a20c10ee0c5e447b219000a28250144cd22f1c094805b0425621325171e14b606c3a1b150d8c872046a3835380d501a0802b88383c1bbc0706556f0a4e42d2a18a10b700636063701ca01d1c07586b0aa24de798c237d0a4c8a4e42d22313d1ffed7dc072f81d500eac0ea6038903add1d3e850a02ee1596d52fa8d4e06bb054d0a410886b1441821dc18bc88f6428a0940513348bc702d8212b115355f06080288df4293229390b488c4f47ffa24dc0a1257b12bdfa10400e5c85dc2833221ac51060877062f223d90a28250144cd22f1c0b6084ac42a4852d80acd037608028470443f1421508240481040d811f81cd6b991474d235ad0bb8546b5be90e4703a1572c852723ffd15ee57911cb915e8c158e57a52b29a24debc5c3ad9161c3eee1ffe8ac7af190a4e43142a5f51a9c06ec06fd81c2417ce85f442f6031bd0c7c0c7b053b21689148c166a0ac40b3f2bc6578b855324e2832a4fada6694237d0a4c8a4e47ffafad8ae5e575c4587158ed57ec850903c623a680e5c07da07dd81ec40fa20f7f07750213c5234885602a40150852fa865446572353819540caf066b0336819d40cfb03340339c154c9753026502e986956078044358e09410ee573111ed0526452723ffd1cbe0eb603ac01d380ea80756075301c481d6e8e9f69af214280b0805dc04278a46910ac04290b91ac7d80ca88cae42a1015201d3c8caa0657821ac19ac0cda0675033ec0cd00ce7055325d4c099408771c128404d0a2814b62e7914f29e290e662b2c074e83e8a2c3a842c1ff81ffc07d207d303e9d0fa80faa039201c941d0c0e87076b81db01e9e07b607b703e3c08780ffe0787a14991ffc0fff456315c21174c570d0757224beb3cc3ff8119e05dc07d5afada78aca54ab82c293912ff542211be8526452723ff8adda90260757224bcad34569c2895b5a350ca8850505070142819540877079d23c991f568cd6033e15a8047b43ff8add437940ef9052642d22313d1ffed6c84298814a80a58175346672333d0cd086694335232a80cac0caf032c832d819d40d3f068f819d01a7604ca14418940518bc8bc702d8217a80884512d460dbaa387ff144adad88042c1d5d2c7146a701b801bf608772b5da33a919540654523508df429323ffd155c087e148d21590195c85f4465782f180cd00ce7047b213280a289406149c8ffe073301db10e9cd658449bc3068293224bcacbb5a2a0b05599a0a4c8c4f47ffa21aa7aec3339ad3019a21a6e8d3a4655032bc19740cae2b46b7f685272256ca8748a2e04c7213604d5410010854042808130a4e43ff03ff85a34567b45f501cb01dcc07d807db21f511f7484e504bf810b294355991acf0042ca257564baced050a9fff042c277f810f02762566a0200a29390b4ab7f66a4b94e51a9d8e8466fec85266873a1405763c1499125f598e0858e6627d6d59820ffc56580eb305264216564d82932141008593e3e149c850a02ee512eab0e8a4e85f503b981ef607d8ac230a4e43a703add3078850a3379561e149d3e6d02824f6e821654e682a116d487ffa163817f426b8456ba1a09195e1a2619f6867e465501958199c068150f904ccaa0d0b0e15fb23dfc0e9807da077503eeeabec3a58847c1d6a2974f9fa149c8fff4563958acabd2561d1cbd052642d223ffd125e05040234b5871198c8665433322a195cbc29391cbc8585049bc23e8293224bc0a08042c1180846a82a40a7014c4c29390ffc0fae4653971b820021691abd88a7a071d839dc0f420f6707b781ef01d4e8b0e02c283df90f64be84467da33f919fe8caa065781964199c0d37032f01a682ea614ba115b21499149c8c4f42708296c0a124a3045d355c682002237d086004004293229390b488c4f6ad621278127e073003b101da01db40771074db4c290b0a0ece6ae1a26fc09c004e102980296c1d76875c428494a81174c3eb0467da33fd19540659069b81a68188c8c4743072950aae08f9b5f58429391ffe8ba602eb01424ab62886b2ad9232a8199c1753022221979195e0cfeab5b290e0a4d075c695003aed7cba05487d090400446fa3ffdab1e844604470112011dc08ef03a201d241cbc8b0e02c281d310e7c85421f17816917d60c9da467da17f81954068e069b8f9f00b608a96544d55172abe955fcab0e55850b91aafd80b083ade0eb485850f8b05266ac0a1614566b35120a4c87a49a890eab42c287c0846fa1499189e8fff42a1155650b10058a058b03e6c0c540eab458701f41aada84e0aa0f07fe07ffb55847d60867e432b01a040d100d2b055ba2b5d0bfc17960ffc0fff4a66a2ea80d1c8caa0340034a923041499aaa08f5b159aae5f1161c05310297093203d8554e80eb455481f368a480aa320aab4a79539482932138009c20a5f02980296ca750d4ef4347232a819f60aab4553a2e9d40a41499149c85a44627a25fca750d52245f5817d80a12552344df813800a600a5b078b23bf90c42d2a0434d22e980cb20cff7d613e6d2f0305266a8ca297c0a600a5b2a77a1a3919540cfb9f5d3e6d149022fb82d22313d17760bbe062d818b81d5e858507c3214999b9c8548052f8295ca064fa120a134a8210d6f8c2149c850929502b1c5176c05d806a7041b81aec06d9037501bb00e12a012152efa120b488621427c22ff9cbd42939a89ab73545d301416950453367c1cb8d970bc25fe9ca414990a080a06a729052642820281a9b5c16950c508bea02fc017e417ec0faf029322939a9a289fa0282014049dfe0fbb43cb23bfd0bb8062445170256ccfdcbb1dbfb41499149c85a54314226fc09c004e102980295c14b654782a3f152710bf005f902fd031a818d60e5a074b82d981f768f17477fa14280bb806254703a1c110e0a870646a381a941a9c06a8035c81b700dc806d90363054d008e08a4e4f6d9489c0f8c8adb42c901211148c52302a1d07968200a29390b4ad48b29e0a128409440946038a839980ec80ed6077521d790a1405dc0a294281852721f690a1405dc146b237eda44e0d4e07c3a1c14189c8c0e2918079482d2a2dd81c7e0f4703dd01efa7fbc1691189ed46345df01691189e85821a3aa2fac0bec2b880310b3de0697cde0443dc100111ac88d7422f022e8089c27f1081305a44627b514117760629046fa3ffd0b04043a19772cba9a8a48cbb4c3c811c408680a8747b732ee5854b2eaaa08b50e1174d512e0b045416651d040042d22313d1ffeb55545f5817d80c4085820543834bda7d42b88046b232a81554842027dd5410149d0cb61a6d543647bdb555aa0e150cd17d4d556a83ad41e6a17a1f61aaac29396e608a0e1aaaa1691189e8fff45f5817d817de0b4f0795a1608150e06214a5ba5e8aa0db52d877f3555878b35558773355582d222bf856c23747454d374882002160864fccf74021008d6857f540f8507196282002237d1ffe843a29fb232a80ca80cce0204a10d02a1a85a443ff03ffd089808d74663a19580cb80cd70340834ac105eb7900c888aba846fa3ff81ffe8cc603400346811ae88770220862380ab8a6b865a50400467fab4d10cb206659f3704004293216910a780a7a053d81d980f700f7a040381018a78a850429e422bf82f068caa043b81104200c8aa7446fa3ffd0cfc8cff432b019640d0206655e570582a5f10a670535add3829334f0509c2057ea5f105264527216911ffc0fff69d4229dc16be0e3b073b83d181ece07b403db23df909ca050a02ee128c0a3248b0e0753a2b1c125e517345cb0526452723ff8244a539403e901c901d0c0ed707a783db81f1e0fab428501770a25a89bf027003c3da5401df2080284704293229391ffed36e42080217c120c0907038801c500e380e46072781cb00e5c850a02ee14dcc9dfe5165685422bdc161c0584295001c490e408e2e456381508125e69820a4c89bf0270038b9a5401c5a080088df421801499a5ee8af729af2285c0e720ec607a701ec5161c058407532b5c03d2c1499a63288cf049794d450e60076203b281da00ee88584101b0890d16543ffda67085841dde080d8a6908e7f0563810e990fc66750ac453441cbe22b482002237d1ffe8446044701cf908d2854202a401995154e865919ff0fff47bf81f401f74074c03ec81ec0a53684cc056301499149cd32103c634c9d14b65294a08f26f7137d2acd9174c2ec744fd37308293226fc7cba3768465d232a80ca80548481d0fff456394c1ca614531003e801d300f603d7ba60b0b0e02c203aac0ea40e5e1eb2530883ba22c3874dc2c3a81d41f65161c3abea074d30245870fba8293229391ffed03a42848afd9a08e854202a40296c4dee2a9e149cd286074d01ec40fa20f7f03ba01f401f74074c03ec81ec0a1822243294da1330a5448ba602ec053150de286f246f32379d1a8e06a506a701aa01b0e0daf070b8357c0d6806cc06d381c080e1c0d7603848367c2a68043c03c634b201d6ec14a4284cddc85272233ca548529007c734af80f408505295622f7a1204293909e852b6428d01644179e0c7f4304d2938527218a118de8a4702f614abca52841620b300c9742b88c3785272141466bc04b902900263909b8899f14ed0526452dd0d1a94f912b1135edcc2149c8a6f028494a62945c1499809484e00f010a4e426614a4913f40a0e29180f2e821e0d0e83c641499a44e8580052b8adfe87bc29391d6e85091fa9a158a4a541499a4dc52654495824bc14be527b439e01d940f440f6aa18351f902ee149d50e80076903d350c18527345c10e640e9b42850fd4d0ac5476e0a4c8a4e476303d1c0a1405dc28e5226fc09c108360a4c8a4e692ca24dc6b6c2036289a01d501d3605dc28c921382883c890c0a4c8a4e690314805137e04e0052b8296ca46e5245291db4909a47a08cf050b148c90e8207866798a484852723bdda4683c3aa476d23d291921d040bb948e6149cd2341d77075c077b523285272142a87c429391cce8e6a428501771b844e5f00bb9489608008fff421d021dc0afc054815bf89fc55d4c12244d74160056ff3fa2149c850a27ff8fd5da41088cf0200229391ffed209587a010e810ee520a03c2a15f80a902b7f0553a2a1c0812a7f103c0a3038a1e2095b0517244a82c0188e98508eeba7469412074f429391cf63bbc0285142143aa547e40bb851fb28c921d000f4d47660e600762a3ef0b0f03b451da82002237d0a4c8a4e42d223ffda3b251da424f024fc0e64050a02ee0fd5da3b688cf28ee81d7110d60444465d232ed195406560667033ae7ac410f061e83aee9e623a6e0bb9464a149c874203b48b02d0a1405dc06ef235380e0a104e031321d593b7e1c8c14ed07c1823821499149c85a5431423ff8142e0a1e050f814401c6e0e3a039c839d81e8c0f4e03d423d581ebc08fb047f94304244a4eff028503bbd5c2a105d6113036bd0db086d9436d23a991a8e06a506a701aa01b2e06f10f54a1c140dfc0bce031322ddd185e05d105cf01e6109b80be744ff03c190ac42ec76ed104004293229390b488ffe07ffb45c10a780a7a071d838f81cee0e7a03d083d9c0f6c85a805ab013940a140ac628bc224ac125e3f5767988ea7a8ba232bc0cbc0668456d07fe5dc90a4e449b880d8753c1691189e8fff68b2a2eec177c0c5b031701c980e880ac69b9d04014238229391ffc1225289d2217c08620710038e039180e4a872c2854343049dfe050a28a483ffd158c37f6465d2197919540caf032a033380cc9451a149c8937101b0712a8a181c490879419a5d8085264280827f80e30d059438d25469291e1b2a149c850a2898a3a589dfe043c9fff0a4e449b880d872fc100111be8430a25339957eaf0ffe03ea511c87ff01f51cb143ffd158c512143a4906c99dfe043c1b980e6a87ff1446c0fa80f4f07c793bfdc0ac2939a2163f2d288814304a2228937101b1441d0eb53bfea21efd5e1f3701dea2124eff286893cc074f41330a20f440ea1a24f300eb50a4e4495812645c1ae6567eaed0ff559aa233e830543f49e6141260a4c88cf0497943450878343a0f0d0fff42c0015083c7eac7442a4ab568a8d2381d0e08870646a381a940d500d8e036501b1a86c429390b4a862842f0017880fb007da43ca33bfc0bb804e5077daa35912b60a2e35630a4e44ad88c08145c50cf4264a265ca1043ffd158c7afa0802951a4703a1c191a8e06a806a301b18104e89776b3b052645272296c0a153f7e0a4c8a4e43ff024ac125e052e052f85d4d199c86684655032bc19f60d1f285793f7d0fb88a160eb305a44627a3ffd158c50a645dd82efa6e741cb09dfe1c5aa13a8bea039603a581dcc0f5e07cf01d699e630706149cceff279a04894a0aa85090200a1695a0fe507302d2a18a1a11485b902fc017e41cb40e9720e38fbba84394215a10c1cba1d3485dca0ed506047b581f45581685dc0a680dde82d2a18a116dc05b8031b031b80e500e8e2797171b8200a1695a0da84a10251025180ec80ed60773c26c821e14170a0cc8e3f073d83d1c1ed74196a0bd41929dfd08fa9ffe5060438b2d550717508f984593bfa1e1cb7301def05a542dc8b42078bc100508e0886627170718852723add1d6c0ea603ac01d500e24074e072f83a790a1405dc021e0d24c74fc2bdca084bd7b458701611eb2414991ffed031281d2afd90a840548281a0aa7829323add0b08172342a40fa117cda8a57021d285a84678adfc58e88ba628158bb1d37d410010802852642d22313d1ffe89be04df8138009c20a5727f40ad840a904f850553a2a1c150c040942d8232ad195c865842e481958195e0659068b034e81a1c056605732165016540c5e431c13fd49fec4ffb27ff93fe5082007165b840e2e8200a10480e68b7081cd707da42c20f87a7f9a3d1c77783dfe4e223baa1f7685840f8d047067f7a23fc5c681ec608e0862867f322c5c6b6c0f0e5a3e8ef78f1fa1528c8b467e49fc4078542c2078c9b840b8e845ca1e020a4c87fe07ff03ffd1f6c0fb7039501d200ee007ac07ad03dd81eee07cc07cd01f581f5c0fa767d622bdc158c4fc1168d01f719f74adc945870138414be4f850eb3052667dd93ef50a6131da52403e6d9edd31bf0a4d07fe07ffab4680fb88ac70587016105b68be6d03aca1f11152e78fe154e8a97576b4fa79f0f0ac69a810582193f33dd0a0941001149c87fe07ffb3e691256093703aca2b1c0b04327e67ba020fc46b414991ffe8ac718df814990ffc4d4044df026fc09c04f6d0f1537f6465d2197919540caf032a033380cc93dd61ffead1a732f08be02bf2f179ff5aa4690ca88cae432d232a8195e0cb60697834e80d20fa0619540654066702bf95a0c33190cca8caa032c81a3819fe14cd7cf10fff456313d9d5a34cf324216355583ff13d850858355503ee210e96c0c1ff80eb2cf53847d05040eb30a26044d0e5916f20051e18bd381913350a4e43142327c0ca231be149c87fe07ffa2ab810fc056546dfa1b811a8e0d4e06a301bc41adc06c5279901f719e7c4f3544278b68c5b6240f20a4c87fe04df026fc09c0078a43bf2af805b46c78a5b46fcf629e440ad5b274d450a4d10260527213940b4a8628677f22dbc177405e002f081d141db607aa03dc01f280fb03c75429322e989e308530052d817700fb4c1da7fd73eb602ee01f6999a135020a4c885a1f598aa5c7cda404942970140009fc37f6465d232ed19540656032a019b819b60681277f90198087901ae09990122080085a46746a1278127e073003b101d940ed04ec82774a1770298ab4a89d8b0a4e43142ab0c0a4027824637a18f853b414999dc689bf027003aed63961d729da808df429323ffd10ee043c047b23aed199cb1cb065501d7119740cea0435a90c829323ffd125c086a0222232ed0cac0ceb021e03aed639629260eb9084f275113add08e08bde0a62b252d0de28de646a3835381aec4eb942491274c2425279c9305258a209ca8dc06a701ac01b1e0d9a036c81bb01bf64eac021e0ebb8238221f898e60484657321228122e430757acae0085fd89d78238217707d00104e62d88a3701a9c06264376037789d2288f72399a1660124c04942287846e8238212118ab62a7995cd08df4627b377108f4050c028701ce00f4207a203d483d6c11cc08ea2728a213c08520856148d2401919568658432d232a80cac0659065b033ec1a2c0d0e0348139b00f6085dc9bbb14cd02a4016911ffece6264a5a22dc15f63e5354c68aa682382413951b80d4e06c7836680db206ec06fd810f00f04cc73024232b99122e048a0437ae0082932e5f10a62052e052f938d1174c4e35423825315929686f146f321bd115f63eb152638351c1a9c06aa03d2235ac1aec06a91f4c2af8008c228f411bd05dc0f61104e46a7037ec0e124e016715cdde85272256c145c13520800862847ffa21bc0878043a022002af80f04b1cb16f32ab0c1ddc8c6f67048940513348bc60557938381e3684a80803210251954065a467d832d84606155208e08a4e428c09e090928f70e1ffe8cea4675a32a80cac068e0803219fa6efc3ffd9bbc886f021e010e80880078258e58b7991ddc859426f70940519d486764655032d8200c8d069b71040047ffa2f180be485e902a4015851a0e868446550195819f60cab068f01025299af93a0f60afdf475705a44627b353d0b580b5a05dd81778177c0bbf062d81d100f724db526db87d9a6e0232a80ca80cce0ba98dfd9197686560340810011ffe843a14a9136e0204c14991ffe8cba034009be9125c29520a87a2a1c55d417705fbf357e9b08884f148d21951195686584655019580cb20cea067d81a101a2c0d0e044313654209ca8dc06a70363c1b3406d90376037ec9abe847066398c72c09088efa657321445280c2e98298ac94b4378a3799116e054806a3835387ca6856146b58376c1aec061102ca0a59879dc14999ac68ba605ef0a384298ac94b43792379915f60548035283538566c8dd70387033ed19febe6d465501964137e0530052d8341c0d3407884623215855ace2a05460d0165064bc41391a9c06d926af010f03c441499149cb1cb077d213809aa485110289029d91e4e8a460523bdc393bd29405713a5d4e0a4cc94a461d1284498dc4d3b453b81cf01ed40f7b269f9350114be0530052dcc769f5b4245948d21969196c069099a34d21423822939209c8d4e06bb0363c1b3406d6036c81ba80dd80dde06fd8121179ca89af18e5931cd148c382255f0235191a8e0d6b26712a728200211c10b48ccf7429e029e81ece04060827334311a9c084f06bb0363c1b3406d90376037ec0908cc73021e0f078238225fc209cca3006a7035d80908848e267cac72c52220afb0553a33ed0cfc8caa032b0341c0d02a45e1e0ebe5d4b8308df666c23e6c11ce08eb267813392541410a410ac291a4803232ad19540656082721a000d080d4e06fdca2087ffac72e545c18a11ffe8aae046302cbc11b685a1463f028dd08b22c9e99103eb6021e1334c1e2d334a998c42454a66810a4523486544655a32b90cb08caa032b032bc0cb327ce0b488c4f45f582fbc08e08526452723ffd209cb1cb06a703bf91aec0d8f06cd01b640dd80dfb043581211091c0a462639ae089109e2be042888f9b491f20d4646a3835ac9940945f664d22f180a0427821e570526537d224b808741514057d98f7846fa32e91976945f465501958178c0cce066b89e080be49753047b23cad0bd804ec628f22439f8bc1499137e04e0052f814c014b64a57263b2a4690ca88cae432d232a8195e0cb60697834e80d20fa0a7fd694cd58db868e82382a6a5118c0491153c2a058238223dc090a4b3042002237d0a4c8a4e42d223ffd10fc05d605d502e9c97404c3c440781118111e073c03a4816c1209ccae6434723538109e085b0217032a80d5c06b0036c832e80cf0087b053b330f4974e0e676576a21ac115e08ae022221cf90e6c852c029722f998e5bce58200229390b488628443f1306914ee053c053d03d9c9460104e657323538109e085b03580363c1b3406d90376037781bf6087b053b3306d192c2a7802d0a3c1d0b243e5d143207b2a12146398293229390b488c4f47ffa2ab810fc4bc745f582fbc0c580f7b082732b991a9c084f15f0210b80d5c0d7b06c7836581b5c06d90376037780e120d4643522353d14ec8d47035281aa01ad606b406e70371897ca086e25d383bf97cda48f925eb918e57b860b370795a246d0a040512044b84ec8238214990c50b1cb078b2265c137e3e6d25eb918e518de852542cd22f3e36b411c1149c862847ffa32580a44064802d0a1648122c07c545670aa350a840aff0be78aef846fa16910b608d1f4657819a0976ecbbe47b5150d846fa1499977089bf0a86ac72c3c352a11f5b4237d149c8c4f47ffb2e8c209c8d4e036c829d9974e3eb642c402c581dec886b021d3a008293226fc09c04aa81dd7052647b512e403bcc11c10a4c8a4e42d2214440a32091a0517828d896924b8f453b83da81ef6077942d821381f5b410010b48862847ffb2ddd0a780a7b0403810180ef0904e4435835381bbc0dfb03848168518de864902f922f18157486804655229a829321691189e904e46a7037780b42859425af217d817dc062c077f213800a900afb057321a291a2c8caa032b032e819560ccf148d4a5f82d2216c10d1c8d1f4655032bc0d000668031423ffd1bbc0dfb03848168518de864902f922f187316ba6344358ef682002237d0a4c8c4f43142203c088c088f047781cf00e9207364a66a41390a04068e468fa353819540caf0384819e01a740c6f59d284ec82002237d08e08a4e42d2a18a11ffe8aae2573a1118111c0448039e12c4d14cc0519048d01228146c4b1b4427caba8827235381bbc05a142ca0152015f6138b15cf0a4e4314221f895d00a76482732b9910b6042e06a70213c57c086ae0358036b80dd80dde24ef835191a9e887b06a381aa01ad606d006cf8236d20ea4aed58e59226c0e6cc9db039f216480b428c96254b859a87ffa2ab810fc086e17003ce58a6806d9a5094aa78238229390b4a862847ffa2ab8209ca8dc06a701ac01b1e0d9606cd036b80db206ec06ef01be01bec0dfb0384829d9948c4ac202d0b18e5164c09160325023790be48d6f42f421aa00b8806c620150628464b031bd0b34a89c14b191b517d691b2e93ce88de46a381ad91adc8d6f470781a941a9c06a80637a37bc1bbc0dfb0363016850c924a4b0be505715acf4a5404bf841391a9c06ae0358035d81af60d8f06cd036b80db20dde06fb037ec0e132a5a08c8dde211be8a4e4627a3ffd94cc858a07b383e6c11d64a87428c83bd910d60afb021d3e1a8527229d99506b1cb95054a81021e07868527218a11ffe8aae043f0291c5ace8c6f631caf70c513807916365a35191a8e0d6b06c391b517c8e085b021701f0110f6086e05ff92769112eb802080085a4652f214f014f44a301f3685548ba9a2b6a52aa1499137e04e002980296c7fd68efe58e58f16a4b33eb3820021691209c8d4e06fd928ad0a780a7a07b3ca4a9cba85e8a52402bec553433ed1954dd0e08e0b1f604cb8dd649478848c024481685860eb75d6ef1047043142135909a88bcf0637a32580b4289162183a23795ad128520a4c89bf027003c1d6e601de2523486544655a32b919540656065781a000d0806681cc5a237d189e858802c482c5810fe0fff5d31a1571178c0a9f143485f29bac812b9bb7c29de4c2c100508e08526452721695174c0bde24c4223dc090a49e124f6a29dc14fc0540039e03da81ef6298f1f59a138014be0a5b03bcaff8c0a320f66453b2ff7d29161b6219f60d2f0331034581a740d0e830d14c54378a1bd11a8e06aa1f44011c1149c8d6b06d782379091429da93a8873c93a708af045701cf90e6c8bff07ffa2bfc7d608542033f250742b6527424e95273831452679116f26ee0c508a7702ec0a384298a86f14379237991bce8d470352835380d500d6b06ed81ad01b760dce06eb8371882971c8e9350298f0293307750b488c4f45f583dec9354052664b7a1a2992cc8caa029802bec1a5e311e0a4c8a5b92cd08df4627a16240b140f9b203daa46919568656068b4971a4a5a10050b4a8fff453b829f80a800f6a07bd9262c1ecc8aff02a1107680a4cbeb35a5da297c14b6adf6115e3fdf541408dba4c1a29dc0e780f6a07bdc1dfa4b3a11c1149ca8e102ec05315929686f246f321a941a9c07020387035d8090885980292011894b242bec0a902b9e0b488c4f42fb02fb8929688b7057d815202ba525464b14313d0c583e6d057dab36823822ed8298a86f146f32379d1a8e0d4e035401ac41ad60daf06db8371c1aec0709248b451e8238325340908ae361aed047042490a148a62d25150e78074c42ee1242c238411c10c50c934453b83df90bb8493c2395b2416399c11c111ee062862d831d490c508c962122104e8238218a192208f6a03e8324a8925688f702ee475682ee48f08238218a1922a490642382f4b50bb406f146f32379d1a8e0d4e035401ac41ad60daf06db8371c1aec070906e348ec8238223dc0bb806286392c7528238323ad1ef60fba42ee123c5921088f78edb04704314323cd124c0598024a1143c55c808db4827316c41a9c0c4e438491460637c19e10cf28caa032b0333819770f3208e0c74a090948ef2399c72b8238218a111ef1d5a8a5c12120a4c85a5638c226fc09c004e1052f814c00a520a57052d922c917bc05d805db1038416ee86f14379237991bce86f446a381a941a9c06a8035501ac41ad60daf06db8371c1abe06cc06eb81c080e1c070906e301aa456540a4e43142177051c2281343c621e015ace2a055308029d918be0c37028c841618a5c325e08028a4e42d2b1dc514fc0a7f02a001030103c0b6705b583dfd0ef287846403122690a400a471447a35381c0c070523288626845733a682383225911ee45ec8bf504704527218a11ffe8aae22b7a1238902e8640062f817b090c20a7654aba36bd0db086da46db235381a8e06a5035401aa81adc070506cb81ba40dfc06f00313231390be485a1460d01858178c0b1b0593a1e6915b408db445b8124409bc8967242a813e10cf48cf64655019580d000cab43f30a4e45171217588ec1c160c4c8c4e460d0185817ee079a42a4111da429c237d2bfa3ffe189e8d6e036281c000c188568241c2365d1a8e0ddb037e0ab590b4285f2445b82c6c178c09a70887a259c09f0867a467b232a80cac069e034e408a846fa11c1189e8fff640ca2b6811b688b702488137912ce04f8433d233d919ee8caa032b032d80d000cab066781a180d38068c047b27adc0acc0c5e4575a21a80ac09ae20b42886f552d0a4e5447a35381b3c06d406e7838180e0a28260313231390c38c73c02310a05d14ec84ee139f0470431421650166e47f422b7a1250165e059804931143c11b6c51c0859231bd1c1e8d470703c46b8238229390c5088f7028c91fad18be0c8f105406268238229390c50c7c42287919d814ec86264627236bd0db086da46db2306817ee468906a381a940d5006aa02cd2383c0d9406fe03780a13018de88db431c02f3c0c0808970244817c91e3e89ae42f4812902584e5fe149c852023bf218e0179e47bb4382a35380ae2c2e60800862646272306817ee0c07030203d991e3ec79f46a7035d81afe0dfb185ca17c90bd209b6026d0a29872fec29b4655012900cf009db421d02298204c11c11adc06c50703119400c3888db444b812248f028d47035c81af88f0e05f246fd21a940d9409ae42520276d0cf08caa066728ab82f4826d872fe910f465501290960c1b240df827b609ad29575054035380c4c8c4e46b701b940e000e0623280ff7c11b688ae0c19475d63ada2cdc8ed6466b63a8862882382123811ee049402cc024988a1e046e55720236d109e4571628e0be64775c1e316e601e0208e0c758447bc7338314315bd8b5247536393c571a2cbc728a3a82323e3935143c8cec0626462731a008d13156e0d7286ba46bb21af11a8e06a506a701aa81c0e0dd706f3038580c4ca8618ab7062846d7a36d91a8e06aa070781bc018de863c0b43104e46a701b580db206ea06ef01c248a04168608e084844a680d76a2d4c5718324116c4313418a1192d19ae08e08a4e4314216858c72891602c9019200a440ace0f1c2a8d8238229398a88456f424291bf18a8a86f1437921bd11a8e06a50355035ac1b5e0ddb06eb81aa481c24702053b21229f5bc11c18dfe3eb80b430628464b0a3842cd411c1149c8628632731ac01efe104e46a701ac01aec0d8f06cb036681b5c06d9037601be01bec0dfb038491b0818de859a451b0a27014ecc6cb46a32351c1ad60d87236a2213c8094b20805e78dde1132e0464233604d682d2a11b9201484c842320dde151a489b602e205f282d2aaf8052c6297a02642dde186ca04bc0a1a05f28238229390b4a862847ffa2ab818be0c960324829d90be4848a028c817a1809485c404278a4b4805429390b4a862847ffa2ab88d368c5f0647819240c4c87044382a82a10d4a0d4e028c837bc1bf605f242f422d9e2d8c11c1149cc66d2287919d80c4c8c4e634481669185c061805770236d09140a7646d7a351c0e031946149c862846eb2375d1a8e06a506d781c2084da29da08e08a4e45770236d09140a7646d7a351c0de20e0f50c30a4e43142381d0e0a8d4706a70383c0db229b118df46678cd7048911b73e800827216691a9c1bb2080285a5453f0150016ce0b6b2122029391adc06e50380038180e0a3fdf0313231398ca008db4457018318ca2852086ef05710c3904fa0577061c8200a29390b4ac5b3453f029fc0a800b6705b583dfd846445ec22fd2147014cc463946a701c140c4c8c4e460d46368314237780e12a12211be85264527216910c508d6e0362836780da406e506e781c001c0c3fdf2302016851bb68ddf46a381aa00df20e0f037f031bd18ee060402f923c7d17b489b604d7814800990879a430e2213c13f605785f369091d116e0877047b2333d0cac0cde067b013e108740b9612df0470448b02c9811b688de4306241d409e284c504adc30c8527218a15512451e4637a35381c1e86e5038001c141a8e3fdf0627236be2ed429390c508c5f22e2917600b4286ee46ef21bc10d4a0d4e035501b901bfe070506db0ff7c189c8a764517860c823822939122c091a053b236bd0db28db646a3835380d540d670707835b80e0a06f0046da1899509915ca08e08a4e4314219200a4406264703a1c151c1c8d4706a701aa81ace06e606ef01ae015de3e4d0b4345b0223bc4aca0e204018200a18a18b52457162cba19208388189a0b4a86284593016851bb68dde46efa351c1a9c06a8037881c140dfc06264627231dc180c19fc0be504704527316080b428ddb46ef21bc11a8e0d4e03550359c0de20e0f06b701c141b6c06265430829d90c2c048a551b047045272245812340a7646d7a1b651a8e0d4e06b381bc41c1e0d6e03828189950c20616551b06284a638c6f8238212110d7286ba46bb21af11a8e06a506a701aa80d620d6b06ed8381c0d680dd706f3038588a8a4559209d06284647859a8200a18a10818081e07bfa1899189cc54a46478166918de8aee060381810116c236e0c5085a1431e031bd2378ab5a81c2531608e0848e047b9140d17bc05dc07bf853150bb028e103792379950a486a506a70249808c40492038101c38186e0c978a3d04704527218a1166e0b2f02cc01250124c0acf0637a29d911b6aae4063d014603f5022da1bbc10740b430a4e628c01468179e827a149c8628463d0301c0c080a76445b21b610d4a1aca149c862846b5a35b90d708d4706a701aa81c1e06d907070a820637c25fe272416950c508fff4557113d450a428630313231390c780c6f4593a1850a96c11c1149c862847ffa2ab808c204921423829d920e886264627231f80c280b275f480303851bc237d08e08a4e622ca351c1ad60d8706d5036bc1b8e06e806ed81bf01c0e44a110ea841391a9c0709225e2213c523484290237223790ca88cae4c3a82498092408970655032bc0b428a76466b019a008840b1b0288b8f082d2a18a11ffe8aae225581685895886264627218f055ac8c6f4593a11840c283e982a5b043c0f1904704527218a10b3004940493031bd14ec851a154fc04a8200a11c10a4c8a4e42d2a18a11ffe8aae0523029d988e805a1463f02c9d88ee8a7e02a002dac1efe8626556b2313918340462046301244181c0ada03cd2b7991e3e8a37446f227ec1a9c084f070310fcd0c38896702f609e3c887cb1c51a9c086f5bcd0470459781660124c046e4427911ac5fbe31cb80950a4e42d2a18a116d60f7f43132aa7d145c051a0637a1c210e1286a506a70369c0e040d9e1711861c8200a11c1149c85a54314235181abc06b9035f01b081b1c0d97037301bc40df2070107078386c870e89af052310f2d12ce04b904bb11095166e0b2f02cc024980c380c6f62152213c57c0be6d053f015001efe862642a40fa100e088f6643528301c0dc82b6e5352846e47bfa1ae172d8189a080285a543143105d18be288f46a701c14209c8a7f02a003dfd504c061c0c4d06284637a17b0192e8c1a22068af805fbe297a54b18c378200a14990b4a8a7e02a0010301efe879a42a40cd1d1a9c0d6606b701b140dca0705062730f55109e3e6d1f4203d99181c0f1f44fd8ce8d11be852647ffa22dc08d8056e458d90f8c4df48cba46550333811ec886a0513010ea1efc14990a54175353c704f882002237d0ca80cce0204a5d4c11eca6fa422804e3865dc11c108dc900a446f2124409e02a96045b22b682d0c5d4dbfb411c10c50c3a621952213c57c0be6d07bfa15207d080f6661d5031bd261885ec04cb21379092243b446a7037ec52ae84d10be50d6e036281c1411b6910f462722b6809a005a1480405f283142317c180e147a511f04014238229390c508b3702cc02498124e0c6f426f226dd0bdc09964266014686aa88a76420603dfd0db086d94352835380d64070c06b701b1418fe88db5ace8301c45b411c10b4a862861b221660092809260637b0ddd1a9c436b45ed30d9416d62be0146fa81386b701c14209c846e47bfa1e11109e0c4e5f2e815207d080c071ecd0a4e431421b641bf60a76431f05f2a1a905a58527216950c50c32c619a10ce4209c8d4e0375037780df00dfb02d0b0d4542e48524063d817c90ba02f6a080285a5431423ffd155c087e083a2317c164ec33c021f0209d1254845802310237912fcbeac02d882f580bd017ca080284610212092a8200a29390b4a887e040f432f85272169510fc085b15f0210f816d6148012fd432a50eaabe08200a11c1149c862847ffa2ab80990c307436221b150d8c86a506a701aa00dd206d906ef035bc0e0c05a142372118409240a76463f02c9d08b00ada0413a31387bfc1b14209c84c843bca213e0244a4b42644100508e08a4e42d2a1ff8127404a10251025180e620ec703b201d980ed40ed603b703b780ee08ee6040b810380b681026215aa213c52348429032a232ad195c8658432d2139419540656065781964196c1721467d834bc0cc40d16069d034380d200d87436221b150d8c8d470352835380d5006b906cb837581c1e0dff06ef035bc0e0c046e446f30ad81dd485dc062730af90922049204db90f18238218a1090888af048b022b8509827020c1914cd830d05264527309b1137c09bf0270014c014b6075e475d30a0585368a4621528443d174cffae08e08d874362a351c1a9c0d97070781b6426182f1d4f4d047061460443d1b0e86c44362a351c0d4a0d4e035c81b284d9a905842422245c85f4293910fc0bde02f80a0910a3209aa4364a351c1abc0d972a870a4e431423ba90bb805710887a361d0d8a86c646a3835380d500d97070781b645ace0706053b24c30189c8c7a18df0a4e43142fad8848a0eea42ee01394221e8d87436221b150d8c8d470352835380d500d97070781b281bbc0706062721899849a05a14647831bd18ee0c7a04d51012075d418a10c780c6f46470192009b843c60800c0b31fff14cd7d670d4e0376015c42cd50185fabc11c17f6e18a2149c87fe07ffa2b1c8458420b476b03dac1f2e0f9a47cf81425f1fc149909c2085a1f5b053c87d67088e0ffc076407a383d5c1eb48f5f84230a4e427281771cdf4149910b42a971f36902b48092b7f6452b0140009fc0cba465da32a80cac065403370336c0d0301c6149c8509052721395f2543c196e603bbe08008a4e42d2a18a10ffc0fff60e0a16e40b740bea02fc017e40e94077203d703de80f9c0faf07dba142409ca41c707ddb077d174c14cd482721a390d20beb646a7032a8196c0dde06fd81a000cb40b4742fa22c6c178c0441021d096782af4149983b43eb342980296dff5c10a4523486544655a32b90cb0865a465501958195e0659065b033ec1a5e0662068b034e81a1c0690830d040142ee0189550c6a84744233ea383ff0feb880aa405260dc224e80eca0edf60d58a4e852721ff883628731039e106ac747d0120733c29390ffc41a8453b81d981eec850902728a3860ad429390ffc3e4420a52213c0852291a432a232ad195c8658432d232a80cac0caf032c832d819f60d2f0331034581a740d0e0348105d41f6c07ac07bb81f300fac050920c28b68c0fb8854882f304704378a379950a48d4706a7035ac1bb60d76046f22d1922202d1e0a4c85a447ffa52ea0b3414990b488fff60b621e881ed407b907bd905a2070c29390a12122502b8c15a8a5d0152015f63e814553227fc150c054202d821598183e0ae642ba22cac230411c10c508bb602ec0531520dc06f246f32a149168c86a506a7024981bae1391464b059a829330335137c09bf052f814c014ae0a5b1cbe10364827c408982730a4e43ff01ee40facc0d40f110a4e43ff015c47fd641031f5f104ac1eee07dc56e4a1f110a122da3441f3e988238229390b4ac0e102ec02ed820dc0b7745a322d1d0de286f246f32351c0d4a0d4e06d781ba01bdc06fc06eb835d80e12410c0242216690b24147247c721e15142ca01208e08a4e4314212500b3024934637a28580b223e3a080088df4238216951ffe8cfb433f232a80cac065406670335c0874040956e4a10d010ee08f64242903840bb00bb6083702ddd168c8b4746f322c6c1a9c090f46bb011400908c0e072ed05dc1eff0a4e450b0283c79742ca815ce8ae646130460852721ff81ef60fb6478b21424176c05d81638a41b81a9c0d767ccf0c4f43ff1030d0c580c5a07db2f9b40bb82b36457d8fba8627a1ff881728c5b031701f597cda05dc159b22bec3ecc10011ffec08920521029c7cda40ad1bfb232e91954065402a43b498293224b80a900fff42aa22a1ca87c1ff80f4440760f5904704293229390ffc3eb343d101eb172f8853102970142409ca3e3445db017601bcca85248370353815f62b8b05a322d1d1aec07a444933eb2863b0c5e846fa2939189e87fe02c4816281ed407cc4284817707c6887d05429222dc0a900afb1f58a4c34573d012077b429390f60bf2d450b01392030c3ffd0878406b60332133010d6ef9a08008fff4204a2a1c5b08155208008fff420101528273454be08e0862842ed02ebc7a5a906e06f322d19168e8d4e06bb01c25fd9429390ffc396d1f5d0a4e43ff1013514ee07667eb30a4e4284854ca023d01203c04de316c9cf92c7ffc10050a4c8a4e42d2a1ff87f7e8a7f02a001cf00eca07a207b501ee41eee8f7b020602dac09ca397846a7035981adc06c506e7838180e0a40041f5b100501efebeb344278a46911bc900a432a232b919540caf0697834e829743e814281027fc1e3e879a4457027787ccc2077168d0470431421899189cbec31f6882d19168ebf2a431e023dc124c10b2446da277c15b422da08e085264527218a1137e04e00298014a414ae0a5b03c221de57fd80f7f4313231397d863ed105a322d1d7da43f2a431e0fb5830e4ff747d628cfb467fa32a80cb2068e069b81a69f40c3ffd0a840aff15beb4bb82c9022bc2b74213c5234846e446f24029099086544655a32b90cb488b7044b8129012b60967025c832a80cac0caf065b03c7d0f3486780697833d81a74069004eda13e10c3cf9ca149c87fe1fa98b6c408e086284827235381aec0dde038482d19168ea493424a2499829321ff9fb142e987ebc10260a990fe9c7f42873c7ecf052643ff03b6c1f5cb97244dfbf519fceafd9d0f4407b97eef3f674200a11c10a4c8a4e42d2a18a10ffc0a7f02a001d941eee8b6b07bfafd4509ca39785cc5026fc1a9c078446e7838180e0a062646272fb0c7da20b4645a3afb487e54863c030e223dc21648494025c937482932fd9d0eca0f6a07bd8fd45299a8a5f052d81a390d208caa065b033ec0cb4291a62e9052643ff0fd4c1dbe3f5144df026fc209cad5d0f150a4e43ff029dc0ecc07b807bb21425fa9ce5e11a9c0de60382bf0e852721395250c29390ffc3f030813054c87e600fb6074781eb00f9807d607d70fad8299a07dc5f9ea213c5b6207fe1f35ada7852721ff87cda2dc95f43a20f80a9409c70827235387d0807091f4f07c485272e5b4244afc3e1ffe8f5b1f258eee8238218a11ffe8aae1efd050187d7894ae4627218991a8e06a5031e01ba01bae0b2742cd2245815dc236e11be8470429321238124c08f6446da1450a5c454c9250c1695189c86265f618fb44168c8b475cb42383d1a8e06fc33ff04014238229390b4a862843ff029fc0a800b76039e01e881ed407b903dd03ddd1ef60b6b1f5b053341efe850902728e62872f08d4e06e7838180e0a0c4e43132fb0c7da20b4645a3ae5a10c780e0f43842351c0d4a146a46eb8fb480c38859a4290012e411ee1374216528267d91062846eda377d1a8e06a8070781bf818de8c770be9047045a322d1d15dc29dd5c570628464783238168c900817cf0fff42a12d978238218a10d720e0f2035091615f008de83482a4894904a49c6b5cf9b5f58c164824242becafacf9307ffc3ffd0a840b1e0ab9040146b5a35bd1a8e06a806a301b18104e84ae2015040143832a18d0d50042659e7062854238fa410c4c8c4e430a39998200a1bc50de88d470355035ac0d522be07c8b05a55423831390c0a0b77437a2dd3d0d5406a957c107fe07ffaf92c3bf43ffd0a84974e299a0afb7cfd2da5544e2da386232311d0b488c4f43070307da71c16911ffe8aaa55daa2aad0a9846f67010311a0b48898644c3a25a8833433ed56589bde209ca8dc06a7037780e12b47608e08ddb46ef2351c1a9c06b906b70121108c411ba11be8fff467da33f919540caf0667019782ea60876270b0fff457d82a990ae885420acd0a870aa90916551b0aff29b9086b7c0b105d46d7af8e036cca0ec115e236e27f6237a149c95324284874e8527214243894293929dc875646eda377909ca093706a383538209c86f1298b0a4e427281424298a928615eef8ba0a90a7027c26052647ffa2b187c0e3e06429321258125c053102002237d1ffe8430021d0f8687c28ab3542c28f8243d24237d189e8588058b0aef874008d6e524aece60a4c8fff45630f8207c0c892f0298839790b0a073e42a124c88293214b84762111211be85264627ab4687b52850c052b014b00a2805121121bdf08703a1c110e0a8d470352835380d7214ae06ef054d05a3c111119748cbb432f232a80cac0caf032a033380d0206647bc90f8f72c50400446faf7800860f712080088df452721ff81ffc04450223022380e200731039c81cf00e800e8643a283a3d0e94074c439b211a00a100e5e4587024dc149c84e502ee0bf7de72ced21cc5c100508e08a4e431423ffd155c087e049b8e4d0209c8c6f46a701ab81aec0d7b03760377809088b260457016851236859a4437220dc0830a5de1ffe8ac71ea1a2bdc7aba2b2e1ed0af5443e8414990b488c4f5ebb01ec07af60444465d232ed0cbc8cbe465501958195e0659032a033380ce40d07069b8335c19d60cfe067d010f058e884ca13e82a20c099c899a42a48172018bc88771d51229780a50eefa0a4c8fff449785d4d7ada3ade0a4c8ffe07ffaf5ac1e9e3962449785d4d1d5c8cce5eaf2bf687ffa1610161c2b351eb2089b42c803aaa0a4c8fff449785d4d1d548cce42a1179083a62100111be852647ff01118111c0e86458703979125e143808d308df42932313d1ffc0fff42c402c581f1e8584058701f011d568542049793de82002237d0ffc0ffe1e7221114088c088e023b023b811de0710039881ce40e780740074321d141d1e874a04030f4b03a64533c2d2c293979e00444465d232ed0cbc8cbe465501958195e065903390341c0d1c0691069b8336c19d60664067f033e87a0e050a02ee01394087805264735213284ec6099a42562f4290a0211a2149c8e5e449bae73829321691189e8fff4a790e5ac0b60854902aa210f00994288302672266918bc8aaf02f501585190e0c86032281739098014ca0a4c8a4e4495824bc1cbc8a1605272177009ca2da517b6810f073541499149c85a5431421ff81ffc3c9442dc816e80bf005f905fb031a818d60e57072d03a5c0f5c07ce07dba3ea91f76a920154b8f30d125e0eb6450b010f076728f1745d3027196844237d0a4c8a4e4627a111119748cbb465f232a80cac0659032a033380ce40d07069b8335c19b60ceb067d010f009940f1753b189f415106099a4267227180a923b9d062f212900bd4050a02ee021dc0c4aad085d51223d90e0a850106a7012b10f2c94a65ea705a5431421ff81ffc3c4545b7816e00bc005e1031b031b81c9c0728074701ea80f940fae47d321f690a4c8a4e5e3a224ac125e0758450b010f07672878945d30271851c417ca0a4c8a4e4627a111119748cbb465f232a80cac0659032a033380ce40d07069b8335c19d60cfa021e013284fa08789544182669099c854904e303179094805ea02850177010ee05f25d5121bf11bf68d4706a701ae40d8a153404c7a41380972075844ff079e8200a237d149c85a543ff03ff877d284a102510389c0e2a0e66076381d900ed40ed603b621dc11dd4bc160222232e919768caa032b01950199c067206838335c19d6043c026501d794fa089c602a4814280bb814520887a21dc0d8a88f646a70bd4c087441320a4c8a4e42d22313d1ffe892b0497024bc0a62052a1cc7a1d39199c8ccf4334a19a9142c0caa032b01964196c0cea067d834fc0ce80d3b021e0ece52a1e84ca03af22e98150e28ba5441827185b5805c8062f2263d0c8c86400362a16501a9ca23e080088df4218010010a4c8c4f47ffaee9d0f440f6a1ddd0111119748cbb432f232f9195406560657819640ca80cce03390341c1a6e0cd70675833f819f4043c026509f415106099a42672152418bc85ea043b8ea8914bc05281da4a16910b92e912119e203644b3052642d22313d125c053102950e64d199c8ccf4334a19a919540656032c832d819d40d3f033a034edd8fc1ff81ffc3b5d45878391c0e8407a603e423e6977381f4629e4ed060a4c8a4e5dc7a24ac125e2c0b43ab23779142c0d4e021e03c39244ab1c611be8a4e42d2a313d08888cba465da32f919540656032c81950199c06720683834dc19ae0ceb067d010f0099427d047872a20c133484ce45c781524138c0c5e5adb017a85816887706eda377911ecbaa246a38353813f406f1038282ddd0bb40c4e54ed018180f8294b60f25040047ffaecd9174c3b401cbe0111119748cbb432f232a80cac0caf032a01a0419fc3b48021e09f410a921eb50aa90400446fa313d1ffe8588058b07ad42ae4ec582934ecf40fa007b0767307fe1d9d217703d64ece00878a53e0ffc05dc0f9905265d8821c701c8c3af64497014c40a54175346672333d0cd2866a4655019580cb20cb60675034fc0ce80d3b02d22313d0878150f42650a53d5174a88302e4017247546317a38001ac642800e3a9080094f274c90401423821ff81ffc3ad54224811280902073a03a083a1d0e90847e074d21499149cbaf64495824bc1cbe8a16046da21bc08780e6b44e32df482932313d08888cba465da1979197c8caa032b032bc0cb206540667019c81a0e0d37066b833ac19fc0cfa021e013284fa0a88304cd213390a920c5e42f5021dc75448a5e02943a4c83ff03ff874f60fab43e801ec00f6207dc5490010f00a4c8a4e4627a1e31138c3a9e022229d6d4dee0cba465da32f90a920caa032b019640ca80cce03390341c1a6e0d3e066b833ac19f404ca144182669099c8c5e42f5021dc75448a5e0294010012a0a8fff45438b6b01654191a0800ba2b421d01054204c1499149c85a44627a24ac125e0531029505d4d529e8eb746672333d0cd2866a4655019580cb20cb60675034fc0ce80d3b02848b1c5720204ca06a7021bc0b60a88316f3217200b92293918bd39965d108e5f008888cba465da1979197c8caa032b032bc0cb206540667019c81a0e068e069b8335c19d60681067f033e9d2f412d1c764237d189e8fff42c402c5855dc100111be852642d22313d74868a5e0294010f04ec604ca02d82a20c1334ba4c42c402c5827c4541608008c4f462f217a82a0a8fff45438b6b01654e5fe0b48843c13b1813280b60a88304cd21339080088df42d22313d1ffe8549021d021dc08128a87020a815510b903a2b42c402c582ae4237d0a4c8c4f47ffa317911ec890f42ac01585190ce5d20a4c8a4e47ff024ac125c092f0298814a80a5c3a0a450b83d3d566a8a1611d5ae804527432e90cbc8caa065781a3819fc14f24af50a4e47ff0e7991e9c0f8f4755a28580878078644e32fdf820023ffd0d1c86904655032d80d00065a12cf055c8200216911ffe94f202d8215240aa88a870204a401919568caa032b0337c0d08098645cb85618ba9aa480199c8ccf4334219a50cd48caa032b032bc0cb20cb6067501a0019ec0684069f833bc0ce80d3b021e01691189e8fff426502669510604ce462f22f18178e064002d822e3c149c92251cde2e6dd1d4c8a1608272547482ec29391ffc0eae4787a2859894c10010b4885a5431423ffd0a9205ea0a87aa53d0950082e02e4813980c8ca45c02ca01580291c055c458d8168550dc8ddb46a70351c1bcc0705070782ddd3dd0313a180e31be1ffe8ac6021d2dc98527229bdcbcc1e881ed45d4e0802b98d08e10ec703b5175382248112846dc543446fc35ad1adc86b846a3835380d540e0f06ef03838168eb968168d0c4f469b834f93724237d08f49ad2172c16c20a726e3208e08dde49130494492705c4201506450a65099613770a4e42d2a2db80f1289c62e3704e52e3706aa1c1d0fff45e3812984cf418a10c4c8c4e4647a769829321411baf41499149c87fe07ff03ffd1f4c0fa747d501c941d0e076c03d403db80f9038a144fd029587194886b1c6801394725289ff0282014081e748eae47932e4d0726c22430222229391ffc0877021e03c3d28be85201638a2f1870448d4e029b278285272e05c3144383d0e128d4706a70361c0d4c2be008052132112be04b06ee70ffe168d03ead71fca24302002237d0b488ffe07ffaa48008888cba465da197919540656065781950199c0cd70675833f8720227b545c78172810ee043a021e023d908128f0f45438a1fc154e87c2457b8b1bd1a9ca76a0b488fff45e3adad821e0890c0888a6f713e8232e919768caa032b019500ce40ceb02650e3bc4cd4243c47b410010874293b081304c242529409820023ffd158e0444537b89f4119748cbb4655019580ca8067203300335c19d604ca026722669094a040942a6015510a840ab604550243cc3043ff81ffe85dc07d5a2b1c714857ee149c8ffe03be21390715c0ffe0787ae01d0a4c8ffe02ee053151f5686f1437a227fc0a08050206a381aa81e748eae47932361c0d5204b904ad8af804c74e270700e8fff45638dda10cbc8caf067f0de0015568ffe02ee02bec7d5c3ffd713c8ac65241043c7137138c19d50ba6700f0a4e47ff03ffd1e1e89c605630e1987030852642d22313d1ffe84cc04358111119748cbb465f232a80cac0659032a033380ce40d070348834dc19ae0ceb067d0132851060c5e5c37a29680c840641064309d55099c899a5c3822e6dc20c2a682e741499189eb868029929d550c880549706b08df5c0c852682d22313d1ffe8ba61c0aa21ac08888cba465da32f919540656032c81950199c06720683834dc1a7c0cd70675833e809942883062f2e0944f6a85ca02e4017240a4c8c4f5c1ca2968190c04ce44cd2100111be8fff42b0a21dc087405581c1388f6846fa1499706a292a0a650400446fa1499189e8fff4527828fc0c8a04ce44cd223d90ac28558021d0243d082a40620b488b7a05bf099b85272b1c51a9c0d76036c8ddec53b41499183c051e09ed05142a1b3813702b0c9e03280c6f87ff0e01c3be43ff80bb80fab537b82bec1ffe8aab45552ae9d150c054c4f6b34e7188f379744fd01499149c8ffe04bf814280a0a0a0e028483ead1e748f264757224bc6fa437f407ffa2b1937d4237d0a4c8cba465da1979197c8caa032b032bc0cb20cce033d034dc19ae0664067d052e86fb6845e02342226811ec8a3b0299213a84f5c1499189e8fff5bb3add010a3c086a044d0de4062f414991ffeb79c05630a4804df48cba432f232f919540caf032c833380cdc067a069b819900d320cfa0a5d0dea86f723767451d827a97784237d0a4c85a44627a117812dc046842d82226817fc08f64310228ec183c13ec0a6508df429321691172c096f422f0235908d08c3f044d023d914760532427509ee829323ffd147404b60563376987ff010f01e1e897f6e6105a442e502e6c4c3414991ffe8b1f028b090f829321258125c052e0ba9a4fe4199c8caa067d81a005b2c54121a8e357a1ffe8a87021c8b67c80c410f0787c11c1149c84986ee90470431421250192c149609341212080285a5435303799bb5c10050b4a8d4603788209d12f42dde6ece143708890526465d232f96e808caa032c828981a6e0cfa0a5d053282d2a12f012ee374f16ef095e05e7013251b0e86c446a381a941b1c06ca04cb89aa8200a1bc50de88d4703550361c0d52618e17fc16c215fc08bf03088ae2046b4556c46fc9f592882dbc611be8cba432f232a8195e0654066701990203088f6422720bc87ffa2b1c0b04042c1ae3327e8293229390c508ffe07ffadc2158d88ca7064f019400fa407d4039201c941d0c0e87076b83d3c0f5007b607c781f2018de8e0f4384a351c1a9c0d8713f40a5f51d5c884f049781410158e0582193f220f86b8c993544f10401423823ff86d263554422281124089404800240812081c3e0732039d039e80e820e8743a303a58102c081b023e011f9b774169517ceb62e0be90a4e47ffa21f8158e36b64533014686dae884f02160d8d91cbe8d4e046d21ac01b2c06d906fd81c241ad6a8fe06a3821ed1dc418a110fc36cc1b4b235380d600d8f06cd01b641bf607096d7d0628443f0daec6d7808db46b5a35b91a8e0d4e06af036381b2e0e0f036c821ec54f031be6d5c3ffe1ffe8dfb46a7035b86d5c236e1ffeb6a746a7035b86c6cb696446da213c15ee05850587039f91d34854202a434bb8527218a11ffe8aae043f01ab80d6006d906fd81c24086c0a764523821ec18deae1745e7a7b6843f0355c10bcd8da149c8ffe07ffa24ac14d405361b402217c0e200714038e038f81c8c07254396024dc0e248ac60216356082002237d08e08ffe043f0d8b1109e363646a701ab81aec06c006cb037ec0e12363b039203a181d0e0ed707a781ea00f6c0f8f03e40c7896b700d87436223ab91a8e06a50215010a01bd40409432a232b919540caf066b019a06ca423b842480b68024e4100511be8470431423ff81ffe8aae043f02578179c05f244d7217b0091004364637a12110838048e05c7223d9181e060852610a4e449b8d8bc6c68842c1cbf06c506f3186894bea35381aec153442160ea68216075685e702f5c5bbc29391ffc0fff5b0e22c3c0e44074003b481e980f6807c847cb03e786b6c89371af4875687ff0d85d0e820f4e1afd8f8f8238229391ffc0fff5b01a285c1c6e0739076303d180f508f5607af023ec11fe0937075322b1c6aaa20060f630ffe1aff0d7e50e6435fb1daf0ffe022283a196b7035e56bbb0470452723ff86bce8e1f039d039e81d0e8746074b011f008fc0937072fad7a11ffe8ac76aab20061d3535b80437b5e18a9a235d91a9c359c52fb0ffe1aee81c901e9ed7562a6886b946bb2351c1a9c0d8706f30d6194bec3ff81ffe8ac71ac8235380d8a0de614bead6182a6807d203ea01ed81d5cb5556b610ffe079d2cc3508bc08d646632199919540cb60347034dc1a6c14cd1a73ab988527212616ebc29391ffc07c843e8a24dc406c1d5a0a4c8ffe1ac8235380d8a06d206f30a5f54fd0359c1ac3054d01d5cb58944ff014041e748f26425c8256c887c100508e0887e02480108810f6a27846af212b808300d470364b57987ffa2ab810fc0d76037009f592a6815926b0c153402a43577835ca1ae91a8e06a503660d5f0131ea7b9425d02f38f714169512bc04c52a3927b945e709ae820023ff81ffe8fab5883a2bdc08742b7f0553a78fc150e087703e1210250ca8a7f1065503c99198c095b06070235d112e279e08e08a4e47ff01c951c9e08fa047f024dc0e24b5551003072e82c134758200a11c11ffc0fff443f0d38110be0431021902198120c0907038801c500e380e3e072301c951c9e072c02050206811f408fe170ba35381aae0d6606b5035b80d8a0d9e036a037980e0a1868442782179158ed49215fc06110cfc822fc11ac8cc6465501a140d1463e20b4ab501039722c380c4c8c4e53868d4310b620bd704bb030b80c2827b944dd2aafc551a895b06cba1668116c8ada06a38376c2d0c169516eea9da04af02f380c0c08b604d5aaa350d92941150c3052658df82bec0a4ca3b1137d214c014b634e14527233ed19fe8caa032c81a381a6e069a0a668311d188c8c1a1a7381c6909720520118114f982d22313d183c0610062f217f02d8410e95dac3ff81ffeb4a65638a35380db20dde082e8d2ad161e072203a001da40f4c07b403e423e581f3c2c0b53eda2bdc161c058502b101f450f82854802a10d2ed52348654432d232a8196c0cfb0348053345534149947620aa7467da33fd19540659066701a381a6e069a0ba988ad9299a14ba052da95598fb2c8006410abe058ed06f48238218a169268a1e050f8144020ba8daf436c21b651a8e06a506a70365c0d9406c514bea50803d1889e208e08526431423ff81ffeb43a458782c5c0b18072203a001da40f4c07b403e423e581f3c063103ab224bc158e042c1a38a1b151a9c0dde1605a2bdc68ea22e50fa3052642820ade456feb1d20a4c85a447ffac78968a8850402c10c9f9107c227842570263d0972079c422f02359198c86665180a32a8196c0a860347034dc1a6c05b04a66852e80c20311a0a4c8fff43e8a8b940b428ddb4377237791bbe8d470352835380d500d9706f78355c0e0a3257037f01e7156b009fe03e0a16000a842b7f2f03052647ff0c7d9109e320011218d069125e0a5f074d83ab90ea40eab072f01c441d4e075a07578a4802ea68cce4655033ec683c0eb75896a16105b4c5c8e187414cd18eca2bdd63a4cf581d560e5e029323ff81ffeb3d6074d83ab90ea40711075381d681d5e3403452d8c5c84dee0eb75896a161015ee190e2e47052647ffacfd81d6eb12d42c202bdc2e46854802a102a9d4dee8a5732c30c3a18eca2bdc67d68d4e0353037981bd6043a18b6a1525407c18a11b2c06d906fd81c246410b348452721468179e0a7642f92291809b426cd4a100219c44f0887702a4020f98d0410010a4c85a447ff0ce5d127c04a0071301cc00ec40768076bacf100ec089fe19e28cadc3ba416099d741005149c85a5425c81480221e84ae04af089e1084423b846a3836bc0df80a7644d30267c134e2e1742f92353817ae502e117ece8a0a4c8c4f42948295c09ec89d7460f33a484ad84f1832002fec62f421bc4954149911ac8cc64332232a8195e0cce033d0197813d68529456d0fff4557021f8666e86f14379237991bce8d470352835380d500daf06df8357c0d6806cc06d381c244fac8d9f02b22cd7866fc2b2e66df0400446fa1499101e0446044701d100e920e6f44ff011a166e28582651b323c1896874c846fa313d566a335f42c402c581ece07c907cd8239c11d6062a021d0af14643e312d0fa1334066af040142382b8914c20b356042301244233415f99a84100510fc2e24530821194108c21ee0a4cb34a195b8cd1913fc050164150526428233468637a21bd561cadfc087427274334232bc195c63de080088df4293216911ffc0fff429e029e814f6cc92080088df4293216911ffc0fff5904235380d4c0d9e036a0cbf90a780a7a053d838ec1cee07a107b381ed9661c850402c102a9d19f6867e467fa32a80cac0659066701a040cca08d6446ba22dc5c480799445d023d910d4bcaa656e3dfa1ffc07d203ea03ce908bc08d646632199919540cb60347034dc1a6c14cd0a5d0c4782932313d1ffc32c319522316c0c5c072603a201f496588850402c10adfc0874054865a30526537d2295c10ee0400446fa3ffd30ea188e196d232a80ca80cce0204a23d9150e044c055d2235d294e1a0611be8ffe07ffa33180d000d1a046ba2aed121c164208008fff4553a2a1c10ee040953f8819511e4e8caa1181033182b403cee656e1f660b488c4f47ff02fac0bec062c062d039580e9207d4595b03ee945cac4960a4c850402c10ae2056fe08d6421d0152008008fff4553a2a1c08128877045f89fc41e7ea3021e5704004200a237d0a4cb27d428201608651a08d644470acb8650eab35041f0152808bc082742570263d09720f3715bc8adfc555433190cca8caa032c81a3819fe8d6e11be8c4f559a8c9f90b100b160473823ac0c54af165a68aed60a4c8ffe1931a2bdc64780724074303d3c1f1e043a169a0b1d15bb2054802d223ffd154e8a8705430406156c2087702d829fc40b9231174de30526589681f401cb607b003a60c95c0f4089fe021d015f80a90c94e149c84b902900c354887c100111be852647ffaadfc3c7e0aa74543810250ca88cae4655032bc19740cc6033409be911ac8a571713861d411ec88bf31b30400446fa2bdc0874321515970c8b9088c17fb446ba19950cb20548067f9e3f820023ffd566a321f169a08b940a901e3f0553a2a1c321a8409443b822fc4fe2c82a11be8c4f42c402c5811ce08eb03e82aef80b0822ef0f810526517b027f80a02305a18200c8290b0822e5559828c083c8c3cb946041e821bf6319645eb825d80be4910f45e78269d4abc29390c508d874362a351c1a9c0d9703788383c1bf6c7ae149c862854bea35381b340dfb03848c7891b0e8d4703788c65917ae097602f922f3c20b0a9574637a2919572c1005099084c94c34212e8095c06f44413a1aa8354c3ff81ffe8aae043f0890c63a00eae5638a35394d9cc64863960e9b1800a213d8e54a4e14ec414990ea40eab072f01c441d4e075a075783add62e431b9452f85d4d52400cce4655033ed2b4c152010eec6d619540cfb62e9043a0c3a8c680635c8d4e0353037ad8b6c29391b2c06d906fd81c241c3c3196548502f5c12ec2d6702f92443d134e29da08008de6437a235380d542c61035481025629a14cd62bd0d96036c837ec0e12a63208e08a4e43142361d0d8886c557948351c0d4a0d4e16b38365c0de20e0f070d81b281bde06d906fd8c2e514eca8fe14c62146847708bd70637a249c0be4aaeb192f043a057dabb58293227fc0a040751518107508200221dc30ea314d0a668c578081286544657232a8195e0cfb0697834e82974c4fe080288df47ffa1050150e26ee4413a155109740cfb433f2443d195406560252033380cb8a3960800840147ffa1a41196c065a0204a1050150e26ee4413aa3b1097404a4221f05a442d2a3ffd299a055442a082a180b608b8f05bba2578179c098f45c7212e417ee075143080620861d0c4946252afdf61e90ffe07572b1bd1a9cb1c60a4c8ffe07ffa233c125e30f4039203a181dae0f4f03db03e3c158e042c620f057e045f8bb1c11ac8cc64332a32a80cb206850345033fc0d282da60c8022a5c4f62bbe20a4c8ffe1637a35380d8a0de60382818991834270d079d227f80afc2ec7045f810e84f6208d64a082ef8846fa1499149c86285800a213c0ae22243186a21258125c092f03a903aac1cbc0711047b2333919540cfb16d3021bc1d54b0bb45230c3591a9c06d903848ab0d37ccbe7512bc9e8a0a4c8fff585e03a6c0ea40eab072f01c440a902fdd42470c30514ae30b946a70c2dc1d54854202be1961937b8b6984e768eaa46a730b7981c30ab985ba35381aec06ec53430d5703828a769189c86264603818505b0eade515540383d2818ad6260da300361430400465d2197919540caf032a019902a5c102611be857e02a40c22c61348478023a2f48820021691189eab3517a4222ec165608d65837a33190a7c0bee0655067e40d0a159a080088df42d22313d1ffe858802c481628162c072107b38239c11d6306f445f0aef8154e8aaa454382a18200c84094655032ad602c865602e401a102b0c235928422b9e0a4c8fff452d8295813fc0501117b0c1000afc05481828a10d010d40877182d08bac60b09e3f136787918737a8c0839b4100111be85a45175823d9154e853c2a130444465d232ed0cbc8caa032b032bc0ca80cce066b833f83c7e26cf039b01e4411beb03e2a1b0e2f51810719846fa11c82da426cf078f07adce9ac100111be852642d223ffd093c04a0071301cc00ec4076802d482d5c158e054802bf0c05919540cce043b823d910d4301d5807827f80a0226cf1d7d08df443b8c03c11ec8ece58090913c75f41ff819f60d2605d70aaa82932289811349fce11be852647ffa15082fac8caf032f019a00cd80444447b2295cb694237d11dcba2652fa8d4e06bb036581b3406d90376037780df00dfb03848387851fc2fee579481321099284ba025722788527218a15ace2708453b2146818de85ec02cc017c9192e89a71575a132546c61bc65b4a29d85f350ea703ad03abc52a404704293215c40874273b46a701c1452fa8c4e43132becc0888886f052b8bef81d54af9d55e3abef1180e04c505eb8185011ee2de502f92aaa139e415f050b4b7d608e08a4e47552af1d0c0a0bd7030a09e8951e6a216080088df47ffa32e91976865e465501958195e065406670197019fc2da60204a23d95f3a84140543812904ddc8450105f05a553dca16c55e3cb6957b6c100111be852642d22313d1ffe857117b683a9c0eb40eaf074f2152009c0086b02222536c19748cbb4a2fa32a80cac05e405e381950199c06720683834dc19ae0ceb062f216c111ec84ca02f502ca80a28056144cd210e80ab00409420a890f8527218a110fc2c7146a701ac01b1e0d9a036c81bb00e122d6704cb029d95eb08c5f02f60ab0d2618ab20025d087b8314231bd540a0c7a14318c4e8200214991ffe84e004cd21339082a0bc60487a2c6c0ab0a1ba1ffe842c1772a2b1c565c040042d22bc710a780a7a053d8201c080c05a805ab015f811be8fff4553a5f5919f68cff4657832a80cb2068208032199410d408d74487055c86c3a1b110d8a8d470352835380de20e0f070d81b280db20dfb52150927511f057102bf0bb1c5e1888be054b82359198c86654655019640d0a068a067f81a50322064020a4ca7e3139dab4d008888d4e052b81b141bcc07050c47018994e1a18f7432a29fc419540cc6046b222fd394416950cdc067a027c2259c12de898f45c7986482002237d1974865e4655032bc0ca80cce0332010254da023da0ae2bb8619fc0d2705d70554820023ffd158e2edb44070395975fc10010a4c85a457480bb310a780a7a020302d580ef0857e027002a9d4f18851448ef052657638111109c00efe5d5d0cba432f232a8195e06540667019900afcad06080088df42180237d0a4cae901757213804df4a6f7065d232a8199c08f6428a09de84ec678f208008a4e42d2218a11ffe8efa02a4015f856c22b7f0553a67e4150e0a8603bd216c1171e29da4437810e81a9c2ac30204a1b640e122d670637a9fc414ec85180eed08df47ffa21a8522288f64667215f92314100111be8fff440781118111c088f022401d100e92040405630b9cd0858052647ffab9c408d08e6743322138010d64fda1cbcada554e5052642d22b979527025d41726239791cde88670234233190cc88caa0657819e80cbc04444294898bd40d4169153b00548072f211a10afc0cc64332a32a80cb2068a0347033fc0ae88aaa4553a17240b7c16c252700e5e42342331d0cac06881721235384d9a8b2f5c250fff43828b6c0189c873e45fb815080b0015b2167e153446bb267691a9c0de6298b0b0e02c2017705c5e8b3f5c450548114b02aa959a83a7e08e08484503ba42f0864422dc117407a051810273d40bc293914d40536049b024dc400c2e1503ab01c481cbe1b931d3f0a4e53d686288527224dc400c3a9a149c8e1e1447a291c0c2a5442149c8a6a029b029bc126c0937100302ce81d3c8e5f0a9a2177039e67e5a08e08a4e4314235d81af6070916f32ab0c09088b3713eb8c6f968b2c748314235ad1adc86b846a3835380d5406f10707837781bf62ac307070a18555bcab0d447c18a10df88dfa437f2351c0d4a06a8070781ba40db40ddf16c90c6f84ff01405378c11c1149c849a083ca7e8837e237e91a8e06a511dc21b28179c50fa0b4885be02e10987852721ff81ffc0fb607db81ca40e540e8f03a401dc00f580f5a07bb03ddc0f980f9a03eb03eb81f4e87dc42850b6a5149c87fe02712da782d2a9da10b62a76a16fc267a0b4885cc02e4855483ff0b60408781e2a0af86442209c940f5a3d05a545db817645bbc1214a86c1951195c8caa0657832e80cd008760ba9a7ae82be0aab87ffa53c8150e95c64af49bea149c862847ffa2ab8148e0c8f030a029d90b42a9da028c8b2783142301c374ca76a0a9204b809dd84c28293216950ffc2d6f45db8176416ee8de646a7035d82a682d53457b82c380b08075943e2224bccfcc14990ffc2d644495824bc0eb28b0e5abd0d471ad70a4e45230291d55b41ff85ab08af716ae015f80eb2904e46a72d53852721ff8126e057e0eb307fe169581d655a682d375aa10fff4557021f9691c10010a4c8a4e43ff03ffd33f205480553a2a18150e17f90204a9be90ca884e0052d832a80efc8cc6043b823594fe208bf079528bb079f41ff80b0819f90f8908df4293233fd4dee8659052d8199411ac891e56db0a4e47ffa2ab810fc09370587041391a9c0d760370037780e1205655a3b289c5153047045272b36431441ff81ffc147e16360fa7852721ff81ffc2d08167921ca01d1c0fae47d321d610fb4a8d6449b82c3947141005149c85a5431423ff80bf005f9072d03a5c1f548eb647dda1891126e0b0e03832a18d508e86a80423012e80d8c132208e08a4e431421ff81ffc0fff4557021f859a8072a03a403d681f340fa743aca1f71126e0b0e0827235381aec06e006ef01c240aca0b4745a32924d148c0a4720352cd0072f81c4858f8afae1ffeabf70200a11c1149c862847ff021f859568449022501200090204820743a206c08fc0e9a449b8236d1ad68d6e435c2351c1a9c06aa06af01bc41c1e0dde06fd8383810f60c4e54308ab0c556831be080084014238229390b48862843ff03ff81ffeac7d421902198120c09070392a1cb9126e05480553a2a180a840a870390210250ca88cab432c232a80cac06590693034581a1c0bae42b302e3c0b9229da4573235380b280d9a06ef01c240b42aa0627fd2c7146a7035d80db206e006ef01be01bf6070958d10aab4555215253a0c1a9857c0a5f60dc00dfb0384ac07852723ff8194e06521f570ffe15fc8b13c1d5c8ea603ab054d162bc14990ca88cae4655032bc19740668137d29c9c09c03a7a0800852647ffa15c40a90273b0553ab10074f410010a4c8a4e47ff03ffd587807b107d5a1f44126e057102a40a760154e8780454381380081293664df504004293229390b4887fe07ffab01d126e105d160585e05150c0542054382a78081286544655a32b90cb08caa032b032bc0cb20cba0693034580cd00d0e137d29c9c175c8566027001de90b9206284573215d10b2808b71447a168550c60c5f02f6016484edeaae3189d0470431422c5c0b1816860c508ffe07ffa2ab810fc07a803e4015904fac0be742fa22f5c0bd8140a37ff0fff55f7a64381ffc2bf207d5a16147c743ff80b0c0b0e0f850ffe07ffa3ab957c43ade1ffc0fff43530a5f557c00eae475ba51f857be85840c870eaa881f0401820021499149c87fe07ff03ffd0a900aa7454301508150e0409432a232a819740d26137d22eb909c00b8f15e3a41394fd009370ef90eb754ed0eaa82c101499577c235b55bda91a909c096761ffe8cfb433f232a80cac10064340810d0150e15720800852647ffaae9d174e14cd43482a481196c04e0032d0a03c08128a87154f040042d223ffd15568aaa454389f35081285cc032a232b919540caf0697834e82974311a19540659065b01a381a6e0cff069b053340b6094ba05552173062343ffd0a8424c715570526433221999195e0cb6032f034d84df485300c43043a043bab6d82a4815293e6c8d6d4e522aaa08008fff45d3853355028068e4348232a8196c0cfb032d07ad4553c100111be8cfb467fa32a80cb20654066701994081288f6422608d783472347d0d208caa0657832d8198c0668032d2b4186272ad38313416911ffea920137d216c1197696a245bd1eb48200a16951ffe8aae043f0a7690c0a0bd702e889ee50be4841a159c85e8846b2235d080088df445d822f811ec844c081304d0042f210884dd415205554237d0a4c847a03a9224bd35a43cdc3b7e3cda0800843011bf0caa066717538200a11c110fc2b23043da209d0922ab92080284220423846e8238229391ffe8aae047b81244124e087a15660ac291a8e0d6b06d5036bc0dd00ddb046da29d90b428b2754ec0116451bc1005149c85a547ffa2ab81a8c06e103788386c104e8acf064baab910d6c8d6e4352835380dc806e906f781b641bbc0dfb053b216850be48b27422c0abad170c0b8715bf05a547ffa2ab816ee85e842e8813449864a470200c16951ffe8aae05c3018140be48dfa437f21a940d5006e906ef82c9c2d0c3ffd155c0d6b03740376c1c0e08db42d0a313915b42c9e08028d9743662351c0d4a0d6b0352011b93db8236e1b1e0d9a036c837ed53c418a11bac8dd746a381a941bb606fc03840aad4637c1bb1531c31390b4a86284603018f018ee05a142f92166917ae0dd745bba1a943794365d0d988d9b46a381a940d500ddb0a5703769380c18a11ad60daa07038236d189c89df063d0a37843b93f986eda377d0de08d47035401aa81b1c06fe06db2a788200a236d11bc8846119d0a4e5540029d90db08db6435281aa8295c06f00b4304704527218a118fc0a3602d0a417c242424682d0c29390bd80a471503217c926ce29da080088df43ff0203c111c0448023b023bc0e7807440747a1d2410de2a4245d32a6282cd288f8527253150bb80bb60378a1bc91bcc8de7542921d311a8e06a506a701aa015f60d6b06db8371c1bb606cc06eb835d81b8c0acf1502a15200bd80a47026f21318097229e51cdf0a4e4314215205442904e46a70363c1b3406d9037601c2453b009961503031bd511eaa0502cd2a18c148c0a76463d031380e988afb14bb2533527fa345a1ffe854202be01551261a15d20a4c8a4e431423ffd53b0104e4733a353809c0086b06c7836680db206ec0384826585404074c55030a23d18deaa0502cd2a18c148c0c4e463d0a7694aa0a4e82382a23d124c166a0a4c85a44627a3ffd15f629764345234591a2e8caa032b032bc19d40cfb0697833981a3c069c035002a99099414ba05430a20c0b608c5e460d817a81654a4ba0a4c861104ff815d153408d164a5d2195834e4245846dc19e50cac19fa0b4a8de634050a4e4827235381aec0d9606cd01b640dd80dde06fd81c244e10a9c305230a14814eca98c45eb825d80be484d109b9047045272a6c138442c380b0a074c439f253350d1c8d1e4655019581a1e0d1602b6230ec2ba41b800ac89f5a146c29da148c09260248829d9511ea7a64268a50282372a1481ad68d6f46a381aa01a8c06c652f50dde4e110400446fa11200e988afb14b683ffd19f60d2f05532311d188c854205fb818440e7ca9653f5108df4a89a91a8543138682d2a531451fc2dde154c8cfb433f232a80cac068a069b81a200ae894ba02b6230f9263c1a980d8a0de60200a1695298a61ba52c61326149c85744573a18440b280e6f5447a148009724c321954068a02ba22b9d0c2205940737a54f02d0c54f0737c30dc64bc100508e08d8743632351c0d500d4606b78a04d11bc88c6046393f5852721b652f342bfca61417b0148e26ee0874087730eb0bfa18bd04004293224b80a5817534667219a10cd28caa06578196419d40cfb0657019d0523404ca0a87a26695174882e02a4855482ca0646944e041391a9c0d96036c837ec0e120e1e521507c24a5b0f26949586468363241e846f414a0623414500c8c859611ed0d471a8d0514133514cd43482536d196c065a52350fff4a6da10d010d4540608dc841911b70400421482158204c10010b488fff429e029e814f6a2be1ffe886b03bc1875865d033a80888852c13350a4e42d2a18a151fc0b7745eb817c9179e0c6f482c2291c0b32a382149c862845e7025780be485ec0637a146814ec84da217d08af09090628435ca1af11a8e06aa037e03859471c237d0d1c8d1f4655032bc196e06680417a114047b453202f944fb48274a270a62c186464bc35bd099086a80d8d06b946bb2351c1a9c0d870b90904e82d2a18a10bc005e10be50a4e42d2a2ddd17ae28c742f92265909a204d2053b22919366c293910fc0bd704bb01371137484c84523021ed0d8c88c70354035bd372c1691199c86684334a32a8195e065906750347c0ce828680b61055c455d22c6c178ca1ba11bea8a108e128615423a231d431c237d08e08cae4657819a010ee086f047b2a1c8090a121208e086f146f32a14951088d4706a702318085c0d6b06bb0121108ac237a08e08a4e4314235d81bbc070902d0a31bd164c107445230484943b8401829323ffd0a2a05e4099d052647ffa1450cbdc237d1ffe887702ae22c7847b41bd150a486aa046381aa4413c2939148c08c60597892a86ef037ec0b4285f242ca017a42b0c13281ffe8bc70255099b857f8aa78707298d5423c16950c5086264627230b80c2a1ee816ef0400467da19f919540656032a0333819ae9f760de286f446a381aa81ad606a950270628431322bb80c2a13f70b4304014703a1c191c1c8d47035401aa81a8c06c6035c0209d085c40f208028a4e431423ffd155c087e02c9022bc0b428b2e02bb031bd146c091b443721070085c056e446f21b910d4a1ada118c0b2f0af1047047ffa2ab810fc0484435ca351c1ab406c9021b09ab8337019e812de27ae149c84b9029009f682a5280f8200a9b94207a11ba0c22188608008fff53e6a2ea8153c14cd4348232d80cb40409421a27dc8238229390c508fff455709fdd11ee0a46053b21468164e0c6f42cc05a28238218a120b0971d090908d74a4d09d6846fa1951195c8caa0657833180cd008d7444d08f68200a1a980d8a0de6081f1868820023ffd086818754204a22ed13d46600204c2af9380411c10c508b1702c605a2851b091b8314237ec0e120be742fa217b0a64414990b48a74e1fff052642d22313d1ffea5a702d822a1815568cfb467fa9bdd195406590298034dc0d340c474623217f00c1c317a0b4a86c506f326ba826d05f282d223ff80fa407d40b6105264294828ec30ea11121b2c0d9a036c81c244f4c8a66052398708527218a11376a60a14ed04014527216950d8a0de6082702ddd30d08bd704bb0263d095c2278421108ee11a8e0daf037e029d9134e17ca199e865619ed052642d223ffd09c0086b022221979195e17d645a727638527218a10db20dfb0384829d90be485183dcd052642d22313d1ffe8bbb05df83be909c0086b02672527537d418a128ec26c302f9231390bd8063c18df05a546f301c1416ee8c2e0c4d052647ffa138010d60bc70222232e94e8c32ee0a4c85a447ffa1f641f74274e0f01052642d223ff81ffe87d203ea01df109c0086b0a6d811110b608cba465da2f1c195406560339033ac099494060b488fff4543015380a949c4a09a026ea149c862846bb036680db206ec06ef037ec0e1227084523029d90a340c6f42f6017c909a2086f1377054a4b4f26cf1e3508df4238229390c508d7606cd01b641bf60709043b823d910de048502422291814ec851a0637a17b00be484d1137725a70b610fff42c201508767c22fc4f7c169509720c2f0c32098f865506808238218a10908a6cd482c2123018be059a0b4305a442d821a3919540680135c26ea8be30fff853b21468637c33ed19fc8caa0657833380cbc8ada1ffc0f3a51810f268389089e10ea084ba4dc707fe07ffa1a001a5405e54b17085b08dd064618bd0a4e44ad862e5148c0a4e513c212e8131e86c44362a1a941a9c06ca036c837ec20b08bcf028d09b14854c113023448c08489e3cda149c8d96036c837ec20b08bcf028d013590be484da14ed05a54703a1c151a8e0d4e0378837ec16ee8bd70be50b7744bb098f8627a3ffd1574863a0ab908df429322939189e87fe07ff0285c0a180a1a050d814380e38073a03b103b1c0f4207a203d303d3d0f5207aa03d623d6c0f5c08e604750315818ae0ca7123c81d49126e24d542b1095f5137c09bf0270013840a600a5b03c123bb90a1225c203d822c380bb8104e46a7036680db206ec06ef01c240874263202a4099214cea10064655033ed2e941ff81ffe84340543899a119540cb7067d81a001a340d260553a949c5d7416910cdc067a0347025bc0b608b7a05bd82df80ae22655432b019f8154e886f130803cbd09ec857213d70a4e47ffa19e40d0209d702af23c6d16360a2e02d0a29d9148c0a470b350fff52f522a1c10de05545308033ed1e5e8caa0337019e812de04f644f5a3068116e06264707297910d54085b035c046e82d2216980a9298b613d68b9a13dd0fff5304a987919540cbf066d019e019f60696131009869154e84344a130fff4543a508833d0917010de26101e5f07fe07ff03ffd19f60680068d034a8154e85e502be24598527218a109720520053b213790a347b9a0ffc0fff52f5210d0150e258a42aa215f019f6867e4655019580cc2068a032e0336c0cf206810695817940abc8aba42b0097b815cc8ae74613846082b4815a809d80956105f1006465525da866d819e51dfc29d9148c416208028e0743832351c0d500d46037881b18104e842e30d10cbf066d019e019f60696128405549181245882be0aa782d221ff8197e0cda033c034980d2c250805d722a9d16f60b7e02be0275c0f48a44f1e37043a4b810afb154f05a447ff03ffd15f6259d12d388d6d19f6867e467fa32a80cac0659080321a041a36069a021a02a1c188c8c4752638307c0b20236a0b61040047ffa1a390d208caa065b033ec0cb40aab45438409820021ff81ffe94cd45d501a390d208caa065b033ec0d000d2a032d0179408128434054382a9d157c2aea0b4887fe07ff03ffd0b4c054902aa219f90cac0681068d834ac0b208d3a45d6256e12b5a43e87ffa32ed0cbc94ea432b032bc150e0681033801551130e8549277709fa0912895a10874246a057da35b83d822c3849f605dc0827235381bf60709070d0953c087423ab47ffa1520154e8a870803232a819740cbf066d019e00d2c04444435a5088527218a10ffc0ffe07ffa10e848d4043c03c1215204a3e8caa11a7a4019197684340543819580aa8865c067581a041a360d2b1293815f00f48859002af22f180bca85f244cd217b009500c6f478da16440a30060418ff05a447ff03ffd16fc0b7a0417a157915ac16420b488fff465d032fc19b40678034b011110868086b0777294200aa8a50b02d822dec16fc057c03d22115127ec16910b4c057c4a0b0fff42a102a180f4884540300a4ff82f605f287ffa21ac26743bb912ae244f04ed0f1b8293213f80a000f2f478da93c119748caa0347053c808749382149c8fff4222221ac10de043c077721e09145c0520053b254b11b5e85da05ef0351c9d743ffd200c8a8702a4055482d223ffd0874246a0a7908f6946ac2aaa244a052647ffa925d49708af702c281e91158e0542125e214c014b6178142d2233ed19fe8caa032c81a380d3414cd0623a31190bfc4e1a45d624784553a2a5d235429390a120470429322939494489bf027001e091ddca4a14a62a1760176c0de6483703538168e8b4646bb0924d148c4fce4940248f08e10fff45d302b1c45d60afb0555292611adc325880d41529235429390f608a1605872491883a216609c8c11c10bb8104e4824a35381bbc0b4752430b4685a3a2d192064849402cc10748527218a10bb8104e4824a3538148c0dde06fd82d1d26f02d1a119e917e299a91c21ffe8cfb467f232a8195e1006432f13a782d223ffd15548aab454302a582d8410011ffe868e4348232a8196c0cba032d13a8865503318a094179455bc3ffd158c057e486705a445cb0172427b416402af429390a4004b9030c018991c0e8d47036703698a7cc2939145c095b060708c08189c8e0743822351c0d4a06ce0368813a027942d19168e8b2f05971406829321ff81ffc1816465508d3d197c8659067d01a880c9c14ca0a4c8a4e51a388ffd13f40a5b04ff014040a0822eb0797a3c6d0f60989f027281770406c151a4703a1c191a8e06a806a301b18481a2417465d232a9208c3ffd0888843c043581e0945ec3bba0ca8100642a507adc553c10051ffe8414021a0209d08888977065da263d0cac04a404ad833ac13343bba149c84e5052723ffd477607b0501b08f590868050a07ffa2a1c47d408d64663a19950cac065911cca33fc157c2a9e0a4c85480553a33fd45d6865904df813800cca078247772235d089c0f1b51812364832b239982932138429e422eb1557052642d223ffd477ca2f74655032fc198c0cda033c033ec0d2c1816446ba138009c208ab51e022a1815568b7e05bd89d783008255c4ebc2359198c8caa459b2355046b28ecc46bc16951b2e06f105bba2f5ce48c8da509d28eaa1974865e4655032bc0d1c0cfe46b7043c0f05040047ff03ffd08742385421a0105847288abe11cca19580cfc235b4347232a80d000d1a472b0ffe07ffa1a041a3605900ab9052642d228e09154e85a605d3819f919fea2eb432b019640a600d2e034d01808623c22ad200c8caa197f04004293216911ffc0fff421a01058154e8cfb433f233fd45d68caa032b019640a60068e03408346c0d3405b04a6681640188e8b7f0abd0f1b422708bdd19540cfb46c308bf1e5f0d471b0f086b0bcb040051ada1a41196c065a045f040982d223ffd299a0aaa4555a15248dec33190cca8caa032c81a3819fe8d36459e3ffe0bca157a1ffea3014a6682a1c1554854a200d0526452728be1137c09bf02700296c0f048eee519ba28380a140f1b43d828be9293452c2149c8fff5191229a82a688d7646a703798298a19da459f87f240a8407b0518088c3429600f2f478da12e412b6514a0b48a30e0797a8c081e36889f046ba3319198e86654655019580cb2068e033c833fc09d89e3f4300015242d846450ad041001460208d6446ba1178113c04094c4a8196945da2aae0d2053364530293a198c86654655019640d1c0cff0a668aab844f82ffc27648bad177c22f880341499149c89fa04ff014041e5ea2981e3705483c7f065a49cd94cd8290152c87ffa33ed19fc8caa065781979167c237d0a4c8fff457b81610459487620473023a80f4885480f1fa33ed19fc8cff4655032bc0cb2065e033288b3114b60444421a010e880342359117c625611be8526515a23b390a901e3f467da19f919fc8caa032b032bc199c0cd7032f08ad914ae19e54b69022ec47b4237d2fb03ffe080085a4514ca29e8100e040603d9278fd19f6867e467f232a80cac0caf066b819780a4ca29d452b8296c33ca96d2045d989587ffa111110d40877200d225a452d04b9029018b982932293944da89bf02700138414b619f903c2a1de9321a88bb045f022fc1e6c98ae425c8148031720790444d0235d198c86654655019640ca80cff31ef06544a0808d68200a21f8104e8d464354a351c0d540d5606c381bd010bc61a208008fff512fa15082c7e843404350545041568409432f21528195e0cfe3c7f0fff4bd223ffd150e0a863003050a149d040142d2a29dc14fc0a7f02a001c780e780e7b03b281e881ed40f6b03dc83dec0818081e05b382dac40120a4e4285224285630fff829323ffd43d407794270021ac158e0444465d232ed197c8caa032b019640ca80cce0339034dc19ae0cdb067581a0419f405dc0e000888141340c4e438221a940dc81dbf07b32164456dc237d08e085264627a18a11ffea1f146a381ae41c1e0c6f4320031790bc805150267226790994a1f8047b21238147c0484429322939427421fe44ff014040f348f1f430b028bc2a3e189a0a4c8c4f47ffa14c90c721eb70abd0fff458f81579121e8a87054302268256421f81aac06c106c38381c10bc200d189d05dc07ffa2b1c42062117029322939431a8511053301464145c0f1f42808871543a08d47070d88750192e85ec021e0784830b01e690afc19f942a50628443f035581b0e06fc0703821780c4c8c8e02f92269c264c237d08e085264314221f818de8e0f4384238591a8e06a50355035581b0e0ddb0703835f81b9c0702035e021780b428626424222c6c1834048e10cb823d9199c8ccf46550195819740cf61055a26fc0a5207844264212e412ce079a430e213e1116e15e21ffe886a044d0243d19ae86560663811a110de08b7125504704527218a11ffe8aae1095a854042d60a7650b92351c0dd00ddb0703816850c4c8b274324031bd280c87084249014840d4a0dce0381015e030e411c1149c8628435c8383c0908852418df0526431423ffd155c0daf436c21b651b6c8d470352835380d540e0f037481c140de00c6f4313216850c2c0b2743cd215a013fc057e02a4022fce424293910fc0485109ea351c42740a76436c21b651b6c86a506a701aa81bfe0d57036281bc010bc20ea0b430ddb02d0a164900541499149c862847ffa383c18de8a4703c2226fc2994951402bf07adc2c7e84342f430a4e4314221f8189c8e074382a1c191a8e0d4e035401b081c1e06d9035601b1818de8a76442f0291c0a447d7e149c8628462f81468179e209a105023139164c0e07438221c151a8e06a506a703638295c9ea9483a229184cbc11c10c50887e10368826511ee04851074840c91a9c0d57036281c000e0a085e062721899191e209a0314231bd1c1e8d4706ed82d1d0b2482b611be85264527218a110fc0b371050082a0189c862645fb83068191e0c6f4707a1c211a8e06a506ab0361c1b5e0dc706ff0375c10bc0a7642cd214700c30079a44ff082b50adc8c0e044b83c7d417620ab465d2197919540caf06670199011ec88ba08d108df42932295c099084c944b38129013b686784655033380cf408f6445d04f883062256c264c3ffd088884342a1f0a4e43142381d0e0a8d4706a70383c0db241de179e209a0627231fd0e0886a50e190c0740150470452728230090884940859229d90afc19f9036ca3d991a9c0c0728f30a4e4314221f80d728d77435e2351c0d5006aa06ab035681b0e06c906d781bf00d900e16042f029d9192c14c8402304705038812110d7290c846a3943d8238212502164927026ed04704527218a114cc0519028d028b840b6048442cc0812518de8b370707a351c0df805f444d3a057835ca43211a8e0b3740a10470501fa2cdc40920484435ca351c0d620dc706ff0381c08b40c4e42b7060c83142166018de857e0cfc8383d1ecc8d4703588371cf97c18a110fc10c80996031bd1c1e8d4706ab0361cd16c1005149c85a54535014d814de0499049b0801914ee0a7e02a001c781c7e073c073d81d940f440f4707b503dac08181534435ca351c0d620dc70703880240bb81b8c462722cf80afc19f907b323038f97c74450be48997426c84c88264a2599181c1dbf1ecd0af702c2067e47b34237d0b4a8c4f47ffa2ab83f5c8b0f02c4016240b140b16072301d040ed00f4e07b381f241f361534435ca35d91aee8d4706a701aa01b6e06fc0371037981b7c055603f027f350b080b3f02ce01678159c07c047e3a3f19158e07e242a103fbc0fc287f403f903f7c1fb60fd703f501fa01f7e854642ed02e1c2fa43ffd3f920ef645639fc28fe2a2ebc37188b3a39e705a545bba1768fcb414990b4885a547ffa138010d60444465d232ed19540656034701a0415768bc605e3816c1171e0b7742ed1f1d8e3d21588167e0b3a059f01770fd1c10051ffe8aae056f2531856dc76203d4e9f8f0fc907e543f321f96471b81ce41d8c7b5610be0710038a1f848fc505a5839101d000ed27e12088a0e1f03991f8482d2a38f81cf40f4603da054d11aec8d4e06f302ddd179c7bd20802847042d2a18a110fc1ed50faa210c40864086604838102810341be30faf02ddd0de286f246f32351c0d4a0d4e06ab0361c0d920e0706c301b300e12085e026b218990bdc0bcf04dd831bd0c2c097e0991062845e7017c909ac86c943652351c0d4a0e0f03821eeb82d2a7d2d1b0e8d47035c81bc43e460b7745e71f1c8200a11c10b4a86284f9082ddd0de28de646a3835380d620db706e38381c1aec0c4e4f9187cb82a688b1a0f6d876fc0f828c0e02b7211690832083a0993045a0add0401423823ffd155c0449044b02058151c056e0f7221600d19c1ce80f4c54d2179c1f1c439d01e983de854d208e086284f8322c683e2c86053c8b05a547ffa2ab810fc0c4e438221a941ab606ca0372076fc0f828adb42e301514086c26ba0c509ef40f7a831391c0e87044382a351c0d4a0d4e06c70383c0e181ea946fd831fc3dce265e0c0a7b960c5086b9435e2351c0d5406fc0703838580be48c4e431323238180c31be0be485ec18df1dbf03e0839f8a9a4100510fc0d56036482179083050fa0832209e08028fff455702a39083c0836099304704293216950c508a170288038e81cec1eb005bba1bc50de486f446a381a940d540d87036481b300d521ebe44df86a6878343ffd3d74865449ed151487ffa7adc2f4674d608008fff45439505832b021a8163c06810abd0bce0f54a1a940e080c4e4302876fc3d2c356c0d9474460a4c862847ffa79c5142e0e37039c83b181e8c0f5607af018d01dde84e004358111119748cbb432f232a80cac0caf032a019c819d60cfe0f201e898200a12e8352c26de0800852642d2a2ddd37fe06f143792351c0d4a06fc070381be80be48c4e45ed226bc09941dbf03d2a30380f1c851204cd212a0a82c14990b4a862847ffa78d10e44074003b481e980f680f9607cf0319c1dee84e004358111119748cbb432f232a80cac0caf0339033ac19fc1e4005bba6ffc0de286f246a381a940df80e07037d017c9189c8bda44d7813283c8807924607076fc3e0c14990a24099a42549e3c82de1e3c87ffa16000a842a9e1ffe857e0e9aa6440f08c100515de857944270a9b8293216951ffe9def03132381d0e08870646a381a940d5006b903788383c0e1806ac036302ddd0b781e100a9a211141c3e0732039d039e80e8c0e96039a2138010d6044442bf074d533f20a872ff30401429321695189e862847ffa21f80e380e4f039601028103407164edf0217809c0086b0222232e9197684c9465501958094805c50258034dc19d60c7f038c231bd0a24064028f1052642d2a18a11ffe9dda05bba6ffc0de28de646a3835380df80e0706bb01c240be48c4e4647031bd180e06043b4504014238216953b668d47035c8383c3b720c4e438221c150d4a0d4e037201c301bf61dbb45c3876f82a68844502248387c0e64073a073d053e10b0067e60802840a040d1c0a8314231fcec4c18180c0a1d980a9a21c810b0069320a4c85a5431423ffd0df80e07062722e180c0c06050603017c9191c0c6f470b21aa80d781d980a9a2217c0e200714038e038f80e2c87184ec70720829323ffd088a0e1f039901ce81cf407344737239f909c0086b0280814480b006ba237c817ca0b4a8b8f02d8874d03a8a052642d223ffd3aec1d6b442f81c400e28071c071f0393c0e581d3a0e2d052642d223ffd0e44074003b481e980f680f9607cf074e877bc16950c509d4f45cf018503ab41534435ca1af11a8e06aa037e0381c1c2c05f24627231dc637c14990b488fff42228387c0e64073a073d01d181d2c1d3a0e6904014238218991c0e8d47035c854d108920896040b1cb38293216911ffe8a17071b81ce41d8c0f4607ab03d781dde84e004358536c0b608a8602bf163f8238214990c509ca40e852285c0a200e37071d01ce41cec0ec607a307491185e1c890f31040143132381d0e08870646a381a940d500d4606cb81bd81ab606ca0363074450bdc1a7e0413a7240d41410051ffe8aae043f0135913548837086d040142382739510be0431043301c400e28071c071f073d80c4c8e0743822351c0d4a0e0f070d81b283952135a0a4c8c2f0e44871a82d2a1ae50d7486bc46a381a940d5406fc070381c381c2c06264e5482e782f94100508e085a5431423ffd155c1cc946a3836dc1b8e06fc070381899173c061402f922f3c18de8e16435501af02a688449044b02058151c057e02b71a338200a11c10b4a8628435c8383c1c361534422482258102c1ca90e59a2e780c2805f24637a37e90afc06a50d19a1b90a22c3ffd155c0626438221a940afc06dc0372068cd151c15ba0c5085ee05e7831bd0c28325e0e440e4703a001da40f4c07b40e46018991c0e8d4706af0365c0dec1c95021e0f0e843f02f5c3920087b04bb04de8200a12f809bc84250ba50526461781e710afc0548045f827f833f219cf046b233190cca8caa032c81a140d140cff034a19008200a11c10b4a8fff4563869ec36261c3944330177038a08b8f02d886e7138c694ee46eda377d1a8e06a806c701bf8333c265e080285a5443f06e31374a881b037e237ed1a8e0d4e06af036381b2e0705043d8265d0c4c8bd702e884de8200a16951ffe8aae043f06d3d36409b450a7822f3829dc0dfa46fda6e310d4a0d4e040b0356c0d940705021b026b90b8a313a080284704de5a10c4120e040a040d017700b4a887e0dfa0706938448d4e06fd82f9d0ba00b9e031321c190d5006ac03631a8182d2a21f81aae06c5038282178099085d10c4d05a5443f070280be886fc46fda351c1a9c06f106ab81b140e0a0b77442f031390b8a13260b4a887e0dffa1710170c0c4e438321aa00d5806c6345b1b500a4d05a5431423ffd155c0b774378a351c1bdc0e0702f4231dc627416950c509bd90df1853c017ce85f445bba2f3c0de28de646a3835381c0e0709031323238637c16950df88dfa46a381a940de206ca05bba13510b88135a0c509ba5437e237e91bf68d470352835381c1e06ca0382813590c4c8bcf374d05a54da922e3c0b620baf0dce26ef529dc8dde46efa35380d500705037f1a8f8200a18a11ffe8aae043f06e31102c1ba5437e237e91bf68d470352835381c1e0d5b036501c14086c0c4e43132135918ee061418df05a5431422f9d0be88bd605cf02f3c0c4c9a0a18df1b920dcc06e351c3e6e320a4c89bf027001cd01dd699eb2a69062847ffa2ab80c6210cf29dd1b870a9a21ae51a8e06fc070399f08200a11c10b488fff422281128112c0732039d039e80e8c0e96039a221ac088894db065da16c10cac0a8605e381a040abc8b1b0db002f9d0df88dfb437f2351c1a9c06a806eb01c141bbe062642d021850185c166a0b4a8bd605cf82e780c4c8e074382a351c1a9c06e606eb037780af4059a0b411b2302ee1b4f85031ac6829326c810b781b450a77069182a688e1f039a21380d9f416951bbc8ddf46a701aa00e0a06fe34fb04014238216911ffe9a460a9a2111408920896039901ce81cf40746074b01cd13458886b0d040111129b60e7e432f216c10b000542065781524a9c4177036409ab435a3040142382169516ee906e0378a53b81a8e1a46037e054d1089208963459047043142285c0a200e37071d01ce41cec0ec607a3018c80c6805dc0293216951ffe9a940d7382f9d0df88dfa46fda68201a8e06a506a701e950de206ca03828160016ee8c4e45c3018180b8a078e44d5014041dde84e004358144830f21112080285a54d57a351c1a8c0d5e06cb81bc40df20b7745ed26b38136e944a4211013210d8a86c646a701aa01bf6070634fb0fff4557021f8d66c12e8d61453c1179c0dfa43528356c0d94043609ad0fff4435850b929b653ca08008401429323ffd104e84140d5a03bbd09c0086b0222232e9195406542a0b14f045e7012c81bf493c6135505a547ffa2ab81b0e06c906f701bf01c0e05f4462722e1816ee85e8437921bd10d4a06aa036601be80d520bda4200a6a54136e946d421104c8825d1a8082d2a6a351a8e06fc070382f9d173c189a1b2e1a8a45eb9a8282d2a2f9d1bf68d4e0382818990ba204dc021e0f06842f04c88200a209d2840618a189c8b860be90af702c2069c90e44074003b481e980f6819f90f8305a54d33a1768175e0b7746f3235381aec1a330d2606998a9a46965142e0e37039c83b181e8c19f90f4b052647ffa26fc2c7e985e043505e84a654169534661a4c0a9a21ae5348c8d47037e0381c17ce8bd605cf052643124217c0e200714038e038f833f21c820b4a8628435ca1ae91aec99da06a381a941a9c06fc070381be81bcc0be742fa22f6916ee8b860647062482228387c0e64073a073d067e473f42178264c16950c508be742fa26888189c862645c3031dc191c51120b4a862847ffa2ab81c0e87044382a351c0d4a0d4e037881be41c1e06e403748377816ee99c102f302e18170e0bda456f81924cfd4383d1a8e381e0b4a86fc46fda351c1a9c06f1038282ddd0c0a313a17ce85f445c302e785bbc524027942c9c2d0414991ffe8ac60c30a295c14b619e5445d822f8c47418a117ce8c4e431323238a4cc16951aec99da46a701768175e502e11be8526452b8296c11ac8cc64663a32a80cac0cce066b987a835ca35d90d788d4706a701aa80df80de6070b02f9d338217d21ffe8ac6046fa14991ffe84e1050302359198c86644655032bc199c065e2fb105a54314217b017ae143418df07fe07ffa1d650ea40712072f81d500eac0ea6075ba2b1c2a6886b946bb2351c1a9c06fc06f30669c2f32884f2e9f052642d2a26fc09c00e9f474f253c00bb80b7745eb8be78293229390ffc0fff4c1e226fc09c004e1052f8295c14b6195003aca1d481cbc0712072f81d581d4c0eb6075ba3a791d3e8ac702c2014282e46854202a41979846fa3ffd08680877047b22c7808a2243e11be8470452726585109e0856021485cec2e9e1035432a232b919540caf066b019a010ee08f64242852d8090887504523028b853b4237d1ffe8aa7467da19f919540656032a0333819ae0877047b221a8163c090f421d0114481ac237d0b4887fe07ffa64cd0e60076202d482d5c0ee88584076722b1c085805420beb232bc0cd0066c0b69023d9117608d64332a196419fe06942fa704ae025c898f82002237d0b4887fe07ffa6465088c088e022405fed08d48cc74332a19580cb20ac70216015080d100cff034a015b115568aa745bd82a585d7463cc321a842c322b0877311d08d64332a196419fe64420b8017961ffe8ac702a1178187ffa2b1c085808d646632199519540659034281a2819fe069402a4016910ffc0aa74555216f8175c85aa02e4815982ba410011ffe8409454397818527216910ffc0fff445d822fc117c189d0c4f861d4085818ae4c6ca16100ef4878543e223cd91ecc07c603e281428097205200c5c863243c8429390b4887fe07ffa1f711f760f7f07dd01e310f0087a0425c814800a0a18b907972226811ae8cc64663a32a80cac0cee066b819e41a5c09ce0487a13b113ac8b1f02e086018527228b812b60a7646d7a1b651a8e0d4e037881b14298a263e080088df447b233390cd08caa06578331819f60cae046ba6285082c10261ffe8ac72f0307b042c207a4846fa3ffd311c88e60563810b00a841781467da33fd19540659080321994113c235e080088df4c40810250854089e046ba3319198e8caa032b0333819ae612e11be86544657232a8195e0cd60334184b8b69150d865da5a890cac0cd72da50400446fa3ffd0868086a201d0c6f45e784d682642132512ec04ba05bba12c4413c1695099084c944bb025785bbc209d095c132630bc612a0800942511bf08df429323ffd0868089e0222232e91976865e465501958195e0cce066b8199008d288d7445d829582da423da08008fff4a87a21a811360444465d2197919540caf032a01990081288be08d3052643ff03ffd158e182d074783b7c0f58075943ee224bc0858058403e221508bd2410010a4c8fff4c08a1ce00ec407b043a921610125e042c03d2215080a900aa7467da33f919540caf032a01978088884342a0b07fe07ff019f00d42064e2797052647ffa5e002f32892f0bf3a1508150e0a860bfd83ffd3002858403ba01f641f745ff61ffe8ece07c301f142ff217a20889074c42c2073e8200216911974865e4655032bc0ca80685034501a3819fc040942b3016c1152e08be02ba217245554100111be85a447ffa5f39093c093e0398016a416ae17d20beb232bc0cbc06680222221a8a86c1ff819fc0d2705d70aab82932281828661306151e2a9e0b488c4f47ffa5efd17760bbe03a205f142f4611121ffe8cbb4bd0a19580868068115750400446fa16912f4a84460447011200e92074c4234a1610198c8cc74332a1cf919540656032c81a380d100cff02b622aad154e8b7b02e505b087ffa58fd0868086a2a1f0400465d2197919540caf032a033f82f0410261ffe8e5e075ba16102e4685420bc725d4d199c8caa067d9781846fa3ffd2c7e84340435021dc11ec9013466722a5c19540cfb154f0a97154f0548154f08df4238229391ffe884f02160216808520856072f01c481cbe0756075303ad8206a8e9b075783add0ca88cae42850161019540caf0b9d85c8d19ac0cda067501a000cd00ce702a105d3c2ea61754053b221dc11ec848502422291808783a7e0a225d4611be94d20a4d08df4ba4150d835ca35d91a8e0d4e06c381bf01bcc5cb2149c8fff443502c78296c055e43a8228b808780e9e426502f1c0958266a0b4a8daf436ca1b691a8e0d4e035401bc40d8a06fe0b9085cb1161c0f7f0a62972982d2a1d5026fa0be742fa21325099085c402e80b77875522c387c7410050b4a84a10251098e862f82c98ae2410010b4a862847ffa2dbc0b700bba02f0017840bc406360637039380e500745074703b6c0f5407b803e501f600b640b6a03180319820ca906e037e237e91bf686fe46a381a941a9c06a806a30359c0d720d970367036981bac0701036501ba41adc06da0a9a0564915ee15b90b5ea5b4d2cc80f87421601d61161c07da4563810a410ac05420204a19510cb48caa065b033ec0d2014cd02a40aa68b67159387ffa21a8163c089b121f04004587016140fb48f874214821580812865446572196919540caf065b034bc1a7406902c3f0526452723ffd2bd2165245330567c2d0c169503ac224bc2d6085842cf50f874b54211c11ffe8aae047b81250164e168a08e08fff4242212142d440ac608890400446fa32e90cbc8caa065781950199c0664047b2235911ae845c2ccb08df429323ffd161c058503ed23e1d158e05420afda536c092c092e0a668527047b411c10a4c8fff42970597c090884850b3203e1d2cf00758458701f69158e57ee080088df47ffa2b1c0a840444465d2197919540caf032a033380cc80cfe047b22a9d11760a970234a2278204c14990b08058503ed214103ac411c10a4c8a4e47ffa2ab811ee0521024a01e790b4489ff0593a16103ed41499149c8fff453b258c50a5c163b03ac214040a08079443ed228b80b080efb47c3a21ac158e0542022221979195e05482a710526452723ffd161c07da428102b1c0f2895fb451715ea87ffa58740eb08b0e02c281f691f0e8ac702a101520154e8cfb467fa32a80cb2068e069b81a68299a14ba29850470429322939119e092f0b0483e1d2c1e04844242828bc0f28889f0abc08d7823823ffd155c08f70593855602d14237d1ffe8584058301f690c340ac70ad281e792be6848e0afda10d010d4548229b604444a6681979195e0cfe055522a589d34100508e08a4e4242228bc139e04fc44fba1098233421ac77dc1499137e04e0052f814a414b60789477da57380eb095d7026e2570d12ce04b902c201e7929581f6a08028a4e453301359135488370413a12e810de26ea08e08a4e4583816142b868a660523013590908848c02cd05a28238229391ffe8aae053b226ed0a32048445938249c2d141499149c89fa0533829ac2b1215ac44df813800f128efb426e213104d5429392b0a85264527224bc2b4a05050f3d04704acd81211090a1578045f88d687ffa219c10d604d61df708df47ffa1238117e0ac7046b2331927a6199208581d62149c8b4745a3254f80f3c957044fd0299c2b0e842c081307588527256100a121d6208e0852644978556008e084844242816481f0e9578045f82be846b4237d198c8caa0667023d910de087604dd87898238214991ffe95420aab01d61125e155a0242212140918091a026b03bed09c0086b05630237d08888cba465503338a86c11c10928092704dd953d8200a11c11ffe8aae0aa5223dc124c0b27446da11b908b0085b104f0401423821211122c08de446da211881ec21ec4dd411c1109e042c088907588a9b810f03c4c11c108dc88de42311014867f0aa78527214800972137208e09521149d0a4e43a7224dc9b2454302d24117046b418145bbc11c1149c8a2e0a8d2381d0e0a8d4706a701ae40db20a76424c94f18a8488f6853b21c151a9c1b6616ee8bd709bd06284313231390c2c0c2f0a451481846fa32b9195e06682a1b05ec192f08df4a84821dc47b416c112b4096b098504004334232bc195c043a081308df421d021dc812c100111be8d1f4348232bc196c0668032d142384e789f78200a11c1112c0e9a473f2181456fc4ab02d2424d824242f380bb417d208e08628458b816302d0410011ffe8cba432f2505d19540caf0543019500ce00cfe02aa210250842261a0a842aae11be852643472347d19540caf065d019a008888496049708f686a7104e85d7817685bbc1691174e0baa0b610fff49d3941c85e78c6f8a07904e841d8a8e82d2a2ed80bb02dde0b488c4f4623a31190bfc0bfa02d82306c62f4149928a6313e112e243e0cac1a620a4c8fff443502898163c0452121f052644979440823825020314422fc0c2208d6427c24fe866341958663c11c1149c8536053781264126c04f242422418036844b9c65dc2aad2714333a216a331e08e08a4e4314214e40932093602fa2121118ee50060da286a50e090a4e42830142078d41a94372416951c1e870946a3835381c0e0de60627218185bbc1810637c148408c424aa149c87fe0653832983ee435380e0a313a133c85e418bd062847ffa2ab818f617a20c508fff45570317c0c92422e10fc0d5f0366144683142376c0df8143d05a322f9d0c920bda4637a1be90d4a1c2211be8526465d232ed195406560667019c819d608f6426501450267432689fe411c1149c8a6f024c824d8221e848448300d878527221f814d40499043d89b786038ade8637a2ddd0e128d4e1bcd0581044f88d784af09ae83142376c0df80b47463d85f4897b844487ffa10d010d450720bcc2dde0ce293f9432c822ec0cca235a1ffe886b022221979195e067004c3a1298094a505e0ca80cce0204a10e047b44b90663410050834041809a906560d110400446fa21d80872403a0bd2173a0b488cba49f5816c119541a3a117c235a1a8e383e1954331a1a9c1c260a4c8a0609830d471bdd0de616ef05e618df0439081306ba0384101a8238218a10b2405910242231bd0d7886aa1c2d059118df06561a3d0c9b18bd0458104f0caa0cf50cdf49c613f285930c6f865793a98413a11582424406482c4237d0a4c88f6449713d7832a040986a70dfb85138c5e8200232e90cbc8caa0657819500ce0040944b58986820023ffd0868082e022221571197686560d030caa0435032e82224237d1ffe8cdf4338232a8195e0cce032f1385852723ff80fa489371d5f08df42932313d0a180a1a0a6506a50d9508df42d22313d1ffe8588058b01f240b6085c002e10ab7820021691189e8fff421a0253c105c05b045dd82ef855d42939138c04e41dd705a546cb81bc409bc897b16ef065e08890409421a04448200216911ffe8aaa4555a2a5c150e0a860204a16c10cb48cb60d210a860aa905a447ffa155115548a86057d81f640ee816c208e08d7609c18484832b0335c487c32a866744c34555432a867dc152019540cfb15550c1f0b610444443508f68238229390db20dde053b224685a3c16950bb00bb605bba10b03aa441d10c922f9e24ea90b60be9047043142432018de84844707a1c2926168d47035401bf00d9005f442688996865d232a832a410050b4a87fe07ff02098094204a204a30251c1c4e07150398839981d8e076403b301da81dac076c43b703b780ee08ee607738205c081c05b402db04b8c0e9c92fb021602939260604e50238229390c5092fc42ca04c842190132c0637a383d0e108d470352836bc0df806fa053b22f9d21ac048449858bda8238229390c50859803248121117ce90d6037f229d90d501b6a0c508fff45d3017701dd48ac702c104bb51a8e0da60707831bd191e09f703b0a1520117e0611055522ba925c833ee0bd8137208e0862842cc0249c18de89b7438421a94366429390a680628497e2325818de92ee1c1f12eb168d0628462f8489425d64bda21261992168e8b26023824bac168c9280024221ae51a8e0d5606c392e686ef235381aae06c525cd065619d7087e042f098e8655068a8293229390c508fff4557021f8158e1224462f818e0256e8485051b02c98168e86ee46ef21a941a9c0d5b06bd01b280d8a10be075d221b809c0086b048da22bc1d9e8542027292c08655019e04edc237d0a4c910f45d3026390bb8084f077522bfc89e411c10c5092aa0912843a0168c8b474940031ec090890610be905d405d585b0823822939174c12684950a351c0d7204844272928082932313d0c508fff4358835ac0da00ddb05a3a31f80c780591027903b3d1d7e88b602a102379109e05dc07752140815fe0bff0555a33ed19fe8caa032c834dc0d340c5e464d0c4782382249c09281270093aa1aa01b360df7037f026dc17b42f9a149c8628436d0377c216e29da149c8628431f031ec14ec8b4746db21aa8378411c1149c862847ffa2ab8168c8ddb4377237791bbe86f046a381a941a9c06a8035501ae41b2e0da606dd01b840dcc06f9038081ac80da206dc0372035b80dfc0db6024222a38244a12364533012480a420a46046da1770186c0a9b05ed02bd817cc8acf063d831dc15b642d2149c8628453b231f80a300c7a09138236d13ec08b6456da1770159e8c36054d8af682382124484041394527411c1149c8fff4557021f822308ba608b32470423be0b4646eda1bb91bbc86f046a381a941a9c06aa06af01ae40d7c0d97037081c041c1e0e1b06ad81b280da20dab036e01b901bfe06c506db01211086c0a8e0292013940a4c91e4446301188159e076142a4026390bb8084f023603ba9186e108a44ff82bec0c220adf455522fdc19fe8622432c869a843f024a92166087e026e043e8238218a11ffe8aae02ca032580b300c8f024221ae50d74854806a381a941ad606e806ed8381c0d680da705a3a42a013ee0b27446da11b90ec28568056d0213c891411c1149c88f7027291ba854305b0830a81858467411c11ffe8aae08bba376d0ddc8dde46efa1bc11a8e06a506a701aa00d540d6706d3036e80dc206e606ad835e80d9406d1036e01b901bde0dff06b701bf81b6c0a8e08bf0464c2124848c02448236d0bb80a9b214704704527218a11ffe8aae053302468145e048a028c8236d0bd00be642ee03238182c0a9b04fb815c0119c8ace15df04704527218a1192c10a8053b2122846dc11c1149c862845a322d1d192c0916048d029d91b5e86d946a3835381ace0da606b7042a046dc237d08e085264527218a11ffe8c6f4707a1c211c2c8d47035281aa81ad606c903740376c1c0e0da7038101af0168c8b4742ca044cd090a0592048b0123012340ecf446f21508109e04e502ee013501dd48eba457f8138010d60aab467da33f919540caf06670197811ec84960889047047ffa2ab809088b27449302cbc09280568046da27d808dc8ada03b0a1870109e0548031283ba90c220afb0555233ed19540685034501598573418a1221a0c6f4707a351c1b0e443e08dc88de449310148527213944c7c293921e090ff46efa1bc10d5006aa037f036d809ca0a4e431422f9d21ac436a08e08a4e431422d19168e8c9603248246821e60a7645f3a42d836d42939138c043c0ebd04704527243a0168c859808732121109c84322149c84e521b30470431423ffd155c05980324812110d728d4706f701bf00bd017c60c9429da1bbc8d4e0362898f8238229391ffe8aae048d01464168e86ee46efa1a940d500def037f017a02fa418a10d7286bc46a381aa81bb606fc070b02d19204e2f9e149c84e421530628463f018f8168e90080be90c7e168f06a80dfd06560cf304f2116d05ec087d04704527218a10b3004940637a29d91c1e8d471b5f0bcf13550628464b02cb8191e09f7119d0a4e431423ffd155c087e02788246d182c086e42b801390159c0a7642910192015de233a195e197a149c862847ffa2ab814ec84d40325017a05f3429390c508c6f43050325d13cc0bdf05ed829d9135628de149c862844db829d917b4063e17cd06a81adf048446a70d768637a325853b413e4274429390c5086d90384829d918fc31be0b4a8ddb46efa351c0d5006f1037f041945bbc25382d8416950c5085e002f08be6837e2351c35cc1ae51a8e376e08e08a4e431422878143e29da08e08a4e4314235d80db207090242231bd0a320a4714ed0401435310418200224e80ecc1026208c903246a706a68200a293909ca103246a7035b80d8a103c442d810b8413c100511bc846e48052132110740426104f0400474d83a9c204c11c10c508d7606ef037ec0e12048445a322d1d17ce8b2603248c6f82848a4e847b21001199c86684655032bc19be0cae04c3a26191276102618de8b260909040047ff03b5c0f6c1026122c1212080088df474d81d481d4e08f64204a19a1195e32ba149c8509099306fe43540ddf82002237d0ca80cce0204a1e841ece23da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20675 24770 == neg 7 ||| neg 8 ||| neg 36 ||| neg 39 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 7 ||| neg 8 ||| neg 36 ||| neg 39 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20675 24770 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 63 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scIncC 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 9 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 17 4 (by decide))⟩, ⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 7 ||| neg 8 ||| neg 36 ||| neg 39 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103)) (b7 : f 7 = true) (b8 : f 8 = true) (b36 : f 36 = true) (b39 : f 39 = true) (b43 : f 43 = true) (b84 : f 84 = true) (b100 : f 100 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [15, 17, 73, 79, 87, 169, 200, 206] := by
    by_contra hno
    have : (neg 7 ||| neg 8 ||| neg 36 ||| neg 39 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 15/2=7 by decide, show 15%2=1 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b7 : CertH5.Sinz.extAssign p w 7 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b36 b39 b43 b84 b100 b103
