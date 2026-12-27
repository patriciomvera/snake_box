import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 92919001325701) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 113810124955783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 18143082831885) (leaf 26939175854093)) (.fork (leaf 18143082831881) (.fork (leaf 26939175854089) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 44532435656719) (leaf 26939175837705)) (.fork (leaf 44531361882121) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980840614172431630340))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698143899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 125736550106432867944038544) (leaf 1335331))) (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104984289445) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 91277957943850287122169894) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))))) (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987412501)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 136617030286625992909299906)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))))) (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127008023044231) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 48933166948361) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (leaf 52232104501263)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 122609573945543))))) (.fork (.fork (.fork (leaf 114912858267791) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 122609439662223)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 44535523155985)) (.fork (leaf 44535388905489) (.fork (leaf 132506252353743) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 51133264076821))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330785941)))) (.fork (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 135804250415303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 105784551419033653416149022))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890961617) (.fork (leaf 123709890961569) (leaf 123709622460577)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 140203907735783))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 149916247450678124873580752))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 134705544077493))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607277)) (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4309253))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4325661) (.fork (leaf 4227365) (leaf 4243749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4325687) (.fork (leaf 4227389) (leaf 4227393)))) (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551))))) (.fork (.fork (.fork (leaf 4309319) (leaf 4342087)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4407703) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424097)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4538831) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4424161) (leaf 4456929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4473317) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4473319) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 12080341044) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))))) (.fork (.fork (.fork (leaf 5702213) (leaf 5784249)) (.fork (leaf 48189956681) (.fork (leaf 48995361355) (leaf 49800766029)))) (.fork (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6267475))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x15698149c87fe07ff1576cabce07f003f881cd81cdc0756075701e000f020f7603e503e580fc40fc603f603f680fd287696aea2127013fe052e2afba2138abf0a5a861e0214080a080714438b23d5d0f4486c006c38366c1b0c0b171ff6405aaaf3cec0aaf3957d114f53afe0ffc0fff6aed940014b50c3c0438b2361c0fa8857220e690358162f1396149c87fe2aed947c109c8052e2a8c81cd80eac078003e501f8aac2c1ff81ffc07b643dd35465ab5884e4a3e107fe07ff156980fe007f1075701e041eec0f9607e301fb01fb407e943b4a1270ab860a168a8b0a162ae00111aad4c1ff80cb825a861e021c591b0e07d44214010a848da8cc74667219a90cc80ccf066b035b80d7806ae291543bdaa8ca331809c948820ffc55a603f655a584ebd51983ff01fc00fe20f7607e303f680ed2849c03ea229390ffc246d4335233580d5c558d03c7213a8a00084e503ccb5544aad295a4aa810a4e43ff01398a06684e803cca10f8162f079a149c87fe07ff01260a3e084e4027281398aa32079943c721fc00fe20e6e075701e041eec0f9607e301fb01fb407e96aa8955a5aacc07a242848223a2a2c1ff84b50555c0fe5088e03ff11515141e0f5743ea23ffd0ae40b0e21e747a8850b916a1109c2d4746c383698304c07fe03ea2215c9cde1da6149c87fe05e3154f8a20c85300297155080fe4c5a843ea2215c0ed2849c058f440383ff01f510ffc54399d830a4e43ff014e414ee0a7b12d430f010e2887164717a1b001b0e06c606cd81b541b6e0d86036a01f51aa4e884e12c510f062a2c29390ffc551e4281014101eae87a2425c8256c4c741ff88a8a885703b4a2c5e1f7429391ffc0fff698a94c95093051f0427281398139c05310294814b00a5c54ee07e781fa00fd40fd6039881d440ef80efa03db01f140f8c07de079721e31a9eea5a843e9215c810af25b61ffc464407ebb53c5178c54390fa50ffe16b7a283d6d7c331847ea05b0431c3533d182e060e060f01d601e0c07bc03e601f901fb60f366a6c83f9d17be0a17031a2895c38941f591ffe8572042b82c388e1046f523d026e200b103eea08028fff6a5ba2078112e0e7e074701d281d3e075403aa81d64a9700eb743a6215c810ae0b0e238411bd48f409b8802c40e9b85efcc42aa52010050b60d4ad4250812880f0c876e45ef8285d12cd50748d7a885710bd03dfc0f28878a56b7a285c7d74100511ccd490440d8103808600431071d01c801c9c072a072f81cd00e6a07390391239190e58d43945e34769820022d7da898893b049f024fc09400e7b03b903b981dd4077903bd03bec0efc0782076da1db1a6c8546d161ea1424141e0ede43b83515c0eec8472442b82c3851b0047c445f811b1296013e21ffe8bc60a6da1dd91c0c87044382a15c810ae06c006c381b100dc006e906ef036980dd0533a076f351381dde858847e70679433d219f10cc80666066b01a380d220d7a56cd402a526b1cbcaa1c21cf81dce0eeb077b03bf81e0e544245e3150e477743bb91ffe8572042b91c208df8c72742a3016203bc550a07ffc3ffda83e079503c881d041e5e079a03c901e581e4e0798079303c39a84c8bc603ca215c810af1e1ea8488b078cd3079447ffa15c810ae53758f41532e2a0e22b99b95d503514fc074907af03e1c0f900f9a07bfa215c161c47a0637a91c20371005880f8304724637b4d8110ae0b0e29b9893aca6d4d3fd42c801648164c07c207df83f1c18ef4646a7ea8f5f03dc83de88dea47080dc4016207b3c100116bed3b5453f815001f0c0f8e07cb8201808080b6702da81e258db08aaf5452819901a6c869c433c81a000d200d760333019a409700cff068f033bc0d720957046d211b108bc53bb15e4a2f1829b68c6647032381d0e088705436001b081b0e06c4037001ba41bbc0dd706d301ba0a674289c079da1e9509e2ad9a08e48509050783ced0f4a84524d8b46f529d721f840fca478745e302b9a7cd41001080288e645afa31bd1ffe855c145294dd50be40be7078d34ddd178c2d97429a029b80a120a0f03d021ea98f508ceb433b219900ccc0cc7035010eec101c841c112aa301c15cc192a28288385d1c369a4d0208a1b000d8806f4038082adc345e048444370b685452c8a9a056b86e2016b68b360fb5402a02c407daa3dc02b9a4f7c100108e4840602260226808f00479075303abe810c93aca6c28b1f03da83c5947da8a7616ad30ebcc1351bae3d043a5c1efc07d003c521f440f6407b129ab8223a3e4c2c1c514a4fb045e30536d1c0c87044382a8c250d800d87036201b800dd20dde06d301ba0a674079e430b031991adc86ba433203358198e0679033c1318a79ec23990a121cb823812256c0a3004ee05238928913d6848445fbc64187ffa15c00ae4372b03e881ec81efe372364e64f62852723ff81d9e076503ae01d800e780e3b03b503b390ec40cc62792a139409cc09cea52f046804bf029391ffc530d298321c70a6121d4a149c8ffe039c03f59198c52204272d2988527218e11ffc0fff696a2197014ee25a8466301978197e0fcf03f401fa80e62073203a881df01df407b607b701f140f8c07de07df0323d9ade871645838361c1b0c070412ce0962829b60f2e57ef8db2809ca078c479fa10d80a0807d242b9091d8839a529c1ab0b0e85ec3c2939a59884e52967a8fd694d43ff80e620732a59752209cb70a4e47ff03ffda5340fcf03f401fa80ef80efa03db03db80f8a07c603ef03ef89cb68f2e450b013980a62052e12ce21e318cda8d8705e302f7c29b68da603e923f5d1c0e8705585f815c80d8406c4198a0375c0dd0241b5615016280f5287d9694e1492e015410a00854934a149cd220427314a510e400e7ea0ff5291439501d2a5c6d488ca51c51f3a4eb0b5f4637a3ffd0be205f205f381cd01d4c0754077f01f201fb60ecf6936112f5160e0b1b07d332a7d0fb4a46d422481518198ea16e157d527103a10391895741d7aa4d8526a444b838e895741cf21ffe8572a4d3526803964ea3a93181d000e440ebb64f844bd84733494d14ec049c024d024dc1cf40ed603b403ae81d8c076603b081c780908c3af8cdb088e291c93bf09d525244073d03ae80e3d3c020d34869c4332019a40d580d76035cbf2f850b148fd080288e6440dd231a6600239915cc44bd42410158a77d42c1c9dd41852058b839e81d740ec6038f4a8f8207010c00862043204830241c921f1a2e16be8c6f4583948910c180c1a0c6115a449a50e5f074f92ae83b2c11c918de87fe07ffa275ca3ea859002c902c980e5c0e5f03a703a7c0ef20ef603e103e1c1f7e07e003f2011d411dc0c7703b2b12f5160e4a8c458f01f410a8c07e642b912a290850042a0803219901a7e06a606b3015791576d1ea39a1516f4392839381d1c4aba0ec10a4e423401260a3c4885703e851e787ffa15200c282bba1ffc07d24cc9a33180f6346b6149c87fe07ff147340e6c075603c001ee80f9407e203f4b474d14ee25a8450745458527345bd0a7445454507068a22e5c100108e48ffe28e0a101408f408f60398a39981cde0cc604ebd09f8637a3ff8a374863e063f03f3d198d46b61ffc51b303f501d440ef807b603e2bc318663146b008e4d1ae423c51ad92758275e8b7c11c918de8b1f02c801648164c0e5f03a703a7c0ef20ef603da81f081f0e07e007e381f9018ee09d7241814635160e07d047ffa15c852a2ca4a28c7816207d7c3ffd0a8d29eaa2e807d047ffa15c87b0613bf09d9946080fccc3155d725052a8bca19c10ce4866406678331c0d580d370ad224ef87ffa2259086c0f164a6dd05283e822c380b0a07e663698faf852722d7d18de87fe288322db816de05f102f902f9c1ccc0734075301d501dfc07b903e401f840fd88fdb063b1441d08d0049828a822c1c1f4c8b0e02c283f798da61f6aa27a0fde6884120c0a2820ae60d1d03e998da613bf03ed2eb9098a22a9117468f2f87ffa15c00ae44fda783f0a4e47ffa2838a27085721f4d0fff688410358a23407da42c4144850cc80cc707d322b98277e13b32894a10d1022c22590ce2867243330333c0d4024ef45e316268200211c919d62a594236220e8091c674a0800847247ffb4424112c8434021a810d8332e86640675834982980046c4517820e8091c6822903819ca10ae3e9a95743b3e16be8c6f43ff143450b7005b9060b8183018340e6f039c83abc0eb20f0707bd03e680fca07ee05b3016d00c7407f0687622c1ca1b044bd0ed54b70452721260a1b098f1452723ffd141c50d502c401f550fb8857202a31035897ec0aaf65bc91c3115cc688e1ffeccb842b907d583ff0215c10ac4bf398c50400452722d7d0ffc0fff684fa29f814fe0540039401ca80e90074a077583d7c1f0c0f8f03e521f30080850ae285a32e3509300a0e285b215c87bf43df910af1b360f9cd0b003b122c7a850c25f897851af6149c8b072850a1260a14407ce65e103ffd8dd69c2302b8015c93bfd4280897a1d8a161c3dfa08008b5f43ff140cd1276093e049f838f80e400e7b073f03b981dd4077a03bf01e011e0c080702db02b98a10c5080683fb211910ae1dda160e508165f201e15161c1dda897a1d72a0fc4aba0eb90a4e47ffa12600eec8572042b940e4a0684683421d03ffd0ac4505a42a314178a0d808965273506887ffa10d4086c50480ed9047247ffa22590ce49319466782cbc19dc047c4247046c85e3100a97cd0193a1db70eef682b2536d0b104efe0b1013bf09d992f44e89d2b2460b435fd1b0c86c543600361c0d8c0e17038b01c18a88411c91ffe85462366b40f88cda0edb443d011f1468819ea0a120ede42a92530126861a5a08e486844943219a4091c4e2210ac4cfe47ea0400423921ff8a00088970226022681c74073e03a301d241d3c0ea703ab21d60a00e3d81a03f085705874ab9852732aed09300e97442b9211808d48ceb4677a19900cd206ac0342140201d6cc6984e1185d14872e8508028501d117e1c3a1a161d2afe160e0fff474ba15c879148857255ca954852733c9509304ff467fba3ffd0fac8572264e1a2987ffb32e10ae41f5a1ffecfe6265c215c00ae44aa703ff01f511ddc072c07bf81d300fa207b26e470fff458393f7d44a4cfe042b90eeea64e0eeea795b3aa49fb01998442bcc4087ffa15c8ccc429391ffe8a0e27e9332c50ae41cb29f9e9c96264e0f7f87ffb3f299f9685720e994c9c0e994f96264e01f4446128aea03d913f040f28843e964309b6145293ec10bdc14db470321b001bfc070a070b92aa4180e0b3e24e62182516b6899b27a30fff42ae12aa4180e22554c9502cf832748e17470da11040d8006c4037a01c680e020ab705ada7f8d84fa8aff02920cb7a2a823c5d14ec470145510fff42b8015c40ae407d103d913d249ed0884e26312215808940cc74332a33390cd0866a433201998199e0669066b0343c1a4e0d6e034881a180d780d1b03570265c4612cf2945e302d7d18de879467b1266c1480633eb0507831fd16ec8f4e45d7cc6ba52508c259e5a4f3b45e3025f8080288e642d821e510f14a29c4d268b6b99590466d4c9d2361c0e188a6e0220011040e0806c20208a12110dc2086e114b2c9a0154c17124612888f27960331c0cf208770200211c91ffe880e421a067cc9a0410019e6011ca080084725ea121990198e0679035613ca50d748cd6033c011b111b488a692dd0d7643323d4283ff13ca03ea453419d243ffd0ae44c02345107fe276393b0d9de848f507ffb3bf09e2c857002b90dcac9e308e5692750ec7424e37628200a23999d524f0c4207010c410cc090604838b0d07234100511cc856227802207c089c089e0240812081cf4be41024e4c12a25e83b180ecc07614f9d073a03ad4cc18200a2399103e044e044f0120660942b9812fc372b22a723ffd6e5a857220e6856909dd28b171dad0b17052723ffd1cf40eba076301d980ec2071e03af3398d514a246d42150331d199c86640667833f81a1e0d6e034301af0132e14d02764227fc14ae2901028203aed086c18e53b11249f93e309b603ff025f89d7c0e6e075701da509380b1788070401447333ab91036040e021882198120c0907039a81ce80e3c849c058b82b983254f6ea9d568e7f255d0ebaa75413a9515cd2a9e0eb40ed6458bccc1a74e93a7c6e5a0ec7424e01d32173c3ffd0ae53a421d1e07b003b0a28580938107846ef21bc10d800d8707030536c162e4192080288e66739a207c089c089e0241039e9142c049c273d33a0d160f30366ed88d9b46cf21b001b0e0e06038a038687c8254428d7a8eb7442702f7c163c08df5f20b754a738139b995743b1a95741d9a163d0b9e9cd24e6b4583cc64a25e8eb9876bd2ae815cc4c0a45838161097aa1d928d5ec0d60ad2100a893e244bd03b222b9a5eac29390ffc0ffe07ffa3f3c0fd007e943f503f580e62073203a881d480ef80efa03db03db80f8a07c603ef03ef89bcc89b6271c8dc619bc046af4497829789978843610b6a15c8877056721ffc084e16a7229390c708ffe07ffa11a012fc0a16021f085b50ae441cd0215091b508504d6c4663a33390cc80ccf0673833e81a4e0d3f06b7033d80d3c06bc0c7482ad89c0695a42682053409bd64e0143c62536d1c0c870443600361c0dc00dde06df01c58133424d24281014100f52caa41e7f0ffe100b8fd787ff056909bd6078c44438293918de8ffe25660d3fd9a268485028203cfd115e095b028c0c97809948c7f46dd219421d743ff81ffe84362566016283ecc3ff81e5c85620603935c89b963b3a149c8b5f47ffadc6114b40a5e0c74b32f10cf28cf6421b10ef10cc80ccf06830343c1ab614995b930501425262dda149c8fff44bf028584b388d8706d3036f80dc80e1a185f936a46e30c6af452d0297831d2ccbc433ca33dd0cc80669068783438132e1d8842fb02fbc0c12860842b812aa5178c33147feb0ffe07ffb3639178c0bdf03e923f5d0ae44d6c4214010a848da8cce466781af029a04d9603c62d7b5269429391ffc099b0266010e849a489c642813341852723ff81ffe860a57550b07c0c10caa943c6217d80854246d421b0331d199c86640667833f81a1e0d3f034301a78132e0ab60ec42134178600a2609590a4e47ff01262623429ec6d96a3dc0e2d0a4e47ff03ffd839a4cd64ad2134109a98892f052d063a50cf28cf6467ba1990199e0669121d0343c199c0d0e0832291b41b0e3343470d010d82b380f2e44cb8301c68f276228ba6884e0215091b5198e8cce43320333c1a1e0d27069f835781adc0686034f01af0156c243a07ff04191486c0d87036c038689a40078c45afa16c11ffc0fff52570906c099484c942520256c12bc0f3f42e221750177c0b76430421855278c3ff81ffe8436021d13448495c04ca42521344c1e5c899706038d1e4268458d1a7fc2399149c8ffe052b814080a0807a9479fadbad69fe84850242223380b490e8a149c85b047ff03ffd092c0536029c0c5f8617ec5d359f281b451b4c842a1236a3cb90d800d870663a33391b6e070403320333c29b60d0f0693834fc1adc069e035e0132909928ab6266b81e31086c34ff4b1a214540a08373d479fa1750096017125bcb2a960b608ffe235ea7c501fae884e12e62c2fd0da28da643600361c1b6e071003820132909928c6e431b22e980bc01712897a3b5a1ffc0e7f077d312f475d43ff86686878c45e333138527211a009304c5e4507132c10e724c9c0e590ffe265601fa899381f4a0ffc4ca946634c9ea6532305c99381f5a994687ee264e0fa7a65021f9499381f460ffc4c9b03f80664d161d300a99248f7a04eb93255136c4bee0f65079266460b501746d32010eb2138f264101d0999068670433921990199e0cc70356034dc98c447d598c72d485d1b09b625f7074c84eb93199136c4c6f442b83dfc1ddc1f09491ea38190e0886c006c38385c1b4c07160c1323b19238903588f0847d598830a4e59f0228f809d88a266e354c5f458702b9a605410fa61fc10010852084f101d4aa9977b07fe07ff096a098988c17039c83c1c0fdc07f043f523f9913ae097e989d0fff42c281519527d199510ae1f560ffc0ffe262412ff03f4c3ff8988a2d4d8ba74c43439d4b07a61ec790850bc54c82b14c3f84bf4698a55481eca4965073410ae40d621de130bc24cc0562057312a9c9258877403df31955908cf97a5d1acc2b439a82b9a612530610ee80ef703c323b6913ac0a173dd34c216553a275878dc293998308e7f03ba03b6913ac492c65f621415c0042939839a0857098911af50a0af96292be884e02372366d3392367a162e0e7a6601074c83ff12f880fe007ca2600268a10fa8c50c4527212625fcc29398994849825fd90f7a2e5c1ff80fa8c1cd05272215e599cca454a9e47d754290cc7433201ac41adc05e90c63085720e6c7a1a3f812a9c8d068774077b81e19142e0bdf6e830a1705efc5d782b112e5515d44bcc04eb92f381dac0768075d03b180ecc076115d384ecc277e48cd0305218080c001442294d049c058dc2e782002293916be849825e0a29fc0a800f2665e10f9a236bc215c7bf52edd10ae09d7118481f581efe0eee03d912a9c0fa2dc8e48e240d625cd0275c97484aa725cf92ead908c877403c322c6a496463cc92be877403c921ec98d0693128ac10a4e63f83151d0fac8a0e8fab0a4e450711f54461207b292bf0c1707bd01fb813ae058892bf09d7020022d7d970e854003e023c9997140762424e12a7a173c3df910ae3e6837110a4e45afa31bd96de8c17078381fb816cc063a03ee21e6996e0849803eaa29391ffe8546042b921185d1a99d6652921454c4cd2ae83b542399967e8496024e01268126e4b61076b01da01d740ec603b301d848d021212968ecb4860e68215c81ac4b4a255392c841ffecb5302ad215188a901c231f77040142d822f182e8a46834250812880ee80ef7278d0fba658b1a29a5909998a58392a9c968007d107bf81ec81ddcdc8e966c293a149c8b3e2582211a009304b13255392c949662c1cd042b92cc181ac0a0e8a2d0eee6ebd41cd042b9257d81ac43bc03ba01e491ecec8301f2992922470c2c58964207860cc68fae85272283896320f9f60e68215c2b4840d688f50400658b12b883ca43ffd0a8c0857949b0a4e42d8218e1170c0c87079b23ee9960e99f443eb2283810af2b520facc1cd042bcae3a580a3b59162f0b9e954e4af62173816b991c40eba03b301d841bfc92e609df951387ffb27c56e5a8b1702a303ae81d8c075e6532a91b5198e8cce43320333c1a7e0cf6034f02ad8110f2b3281ad1fc295a88429042782039198e8cce43320333c19f40d3f06b3033d80d3c0ab6337f0a4e65250ba35952a3e530ceb3292014b728d608e4887a1fdb847c89dd060a86bfa36190d8a86c006c381b181c2e071603831a4487ffa15c895724a97225e873c858bc4bd852722d7d1ffe8498050702359955c8ceb4677a19e1151c956e149c849805070215c3986235e1ffc13f40fa507fe25500fda82572fe4828c0256c8e0490a85f770cc631bb4a9d458b8762a54da2c5c73d4100108e4b72d442f12a3d162e1d7208e48fff46ada59d1199e043526833c8a252592a2a4f8c1d9516363ebe08e48a4e4637a3ffd0a8c4a6642c801648164c0fc7063b81d95163c07e6653d2139a524c1ff81ffeca6e2015234d90ccc06a006a70359c15768aee430a05f983ff03ffd2b4885e60356219901a7e0d663a393cb7058b81d980ed40761252d9035848e24a4d02ad25d1634c4293909ca04e604e7014c00a62052e2357a2b9a517c1ff80ce2b18743330359c2fcd035848e272f6162e3b3e1ffe84367b1d2e8d4338219c50cc806660663834e81ace0ab6043b8100116be87fe07ffa203927240549055f2779c9c9c19c10ce486640667835d80d70536293f486ac433201a684af2841c24f822c5c0ebc8c071452864a8080288e642d8218e11ffe855c24b4927ed178c1a4d112aab0a545388e174386214d014dc0d87036001b081b0c0704037a01c500e3406e10208a2adc095c1a2f02422b68510dc3268114b213690b888ad705fb82efca55500a95d3c56907e98869a434e219900cd20d76035c85360162eae9e162e3aee08008b5f4637a1ff88dea49d043060306816cc063a0318235b91ade86ba43320199819ac0cc7069d01a801ace0678055b017e408d8858803eaa1f7187761b88441f080e82003120c92f849af431c23ffd0ab8078a43ca264a8514a14db4603838191c0e8704436001b081b0e0e17071b037a80e2c0609455b82fdc345e106d4647a2cf80a680ada457f8cb782392239918de8fff42ae01e290f28992a0603919b5349a2dae4507814241c2e8f4e43cf21b008f5086f40675a19d90cf08ab703320199819ac1a2f033c81a400d4a0d7606a701ae80908bf2f4242811f1117e4980462d8188446128ae7063fa1154165c15e216be863044fba1855ba14100108e486ac46ada1ab90cc80ccf066b08c2519d60cfa067b019a8316a6242311a11f28f0ead9c45e30283e336c3ffd0ab80a1612ce2361c1b4c0dea070d01c58617f19e2149c8ffe249621258125c0498052f014c025d640d61238924fc0fd4073203a903be80f8c0fbe076721f491ffc45602357a5690142c402a03ecaf89d48360d87070d01c58a885167d9278c5751d754935249ca3a5a4714f81485ce376243b53dc78200a23991034040e048381ce46e9295a420153de98200a2399916e8bc62466323fd1034081b0207010c008620432048381ce49230c7c924231035848e248e10e590a4e438f21270921c84e50273039190e44bdc61450a898a06b091c49210b7496470a27fe41e515491ceebae4470324d2d0d800a3705fb81b8026cc10050b60c8eb4250812881cfe0ef7078383bb991e60eba424e4575852731f2481ac24712476a2839d5651f5417be1e1a91b88e9607cd03dfd91c4c83023e49035848e32386897a3b1a12fc46af601511f547bdaf7f291b296e861d80dfea46aa27fc908c3e0e919b48cf206b091c4919a87592416874ca3e48f814277e536e149c8ffe03f501cc80ea40efa03e303ef88ba684e504e7014b88d5e94db438221f491b0e478706d303b39617f0c5a149c8ffe2407122901df407c622e9a139409cc09ce029703cb90f18c6af6336a283c142c07d256ce0ece8473229390b6086386442a2c9c0b2a0ef703e205ba11bfc8dff4380a1b000d8406c40703037dc1c3622550305230590f2c860002fb013945d1a85c458c3a1740370a1f4608028a4e64322139409cc09ce23e48f7ac90f0840e072321c897b8d19b6080288e66432921ad089c089e0204020581cf4874243a021270142cb58a38d893b309df818292bc6138d27530e968ee90fff606b091c490ae8e56074b03dfd3e121c6c4793a17d85d1ac81e630f04014473320dd1034081b0218010c89096072c44bf11abd8faaf73213fe4846038f212709086dd8a149c8a0e0282c698824e120f08aa48e774d51a6d65214e4cee149c95a40281014108054f85a0802c827440f01d31905a89ff1f0722939141c05058d073e0563ea90ef08d0697450e3f966587ffb20693e121c6c43b7217d85d1ab187477722a3c10eef952199e0cee8faf063849d984efc0c14938d03010323d1c5e86c6036a060982c169dfe149c8ffe07ffa1ce40eb20f0707cd01f940fd49f090e3624ecc277e079a42fb01829271a04e51746af94c0c0006021920819c1294c8f1e433201658086c0d3a228905b0431c2305c0c1c0c1e0308019100c8a075a07ed829398fb289ff05070281c87780fe747a323c7d17be0634428c0256cd2f51f518faa1f5a0b0c186f31330b0e8a2d0fe7450b818d50e20871243600361c0da207000c1302b98963429390b608638427281398139c052e23d011ef90c1c0c1e5011281f235ea1dd01dee0786450ba43885afa31bd161c2bef430603068183605b412a7818c108d88d6e4332019d0087820063edb040042362236908c008bf045388c18407456923c3d1e590be2073403aa03bf80f7207c803f083f6c4eee3cbe8e44854523bda2f188f08478707bf81d300e5807d607d381f441ddc07b209fa3723858711c208dea1566182e073903ac83c1c1ef40f9a03f281fb84eee1e6a8ee68e56074b01ec00f8807c907cd87c24793c100511ccc766440d810c008620735039d039190e44c68b429a029b961f4100511ccc752440f012040904075503ad01d098a988a7607ffaf904180e22554805a1d312676854602cd0e9b82d8218e11ffec727239fa305c0c1c0c1f079b21f590a8c0b0e21e703ee911b4a255422801c31285a2bfa15cc08e6431c2dcac8e6a8b2703cb3154114ec0c072017473203c9119a478747c251ef4078843d92b65d161c29ed61e70283c08d884600f490774077b83bfc0f081f090edd4703454d11c288e388c17238407d6a38d11c6238b41fb88e103e9e0fca47080fa34713478391c2237d51c411ef447080f65470c4f8fa1d648e101d320f3447080f290f9a07bfa1001161c29ed61e7020f823651bf237d41424d18437f90e0286c003620381a2fcc2c388dea2abe27e8372b07bf83bb80fad1bc20800869c52f3219a419de745627e807d103d901cb00e98dc8e08008a4e45afa29f814fe0540039501d281dd60f5f07c303e3c0f980404236a228388dac84e513bb8f26834d02abc7bf43df9161d1b3612fd1af615cc3bc149d984efc0c043ae40c1504724557a1a691a6e869c5f3401990199e06690337019e40ce40cef0e5d011b1091c21fa16be8ffe2357a29f80b740f5f07c301f150f9c89d7050b82f7c876e0b168c2b0a4e47ff0275c8d300fcf039881cc80ea2075203be01ed81edc07c603ef03ef81fae8a1705ef9175909ca04e60797319b43c64100511ccc686420702418120e0720039a039dd142e0bdf234582c5a305c293909ca04e60723319b43914100108e4885e233ba2c1d4a941b451b4c86d443600361c0d8c0e170382038bca8842add9a0519941d6e07be07e703e780f0a0fe607ef119b1749b19a6136cb65e149cc30842730790857304efc27661d373a270a4e632a919350a60465c43a483ba81ebc0f878b3f463b05ef919591d3c077a03da459fa31bc610852723b980f600a1705ef918c909ca04e6872d1c230527318f88c7284e50273119091e2e8796450b82f7d6b7c2f7e3204122826d4285c8a98eb9a1d2c3a9621738ec6858f81de631b518d48c6c8e7e75cd0bdf8c2b2597450b82b98d51423990c708ffe050d02878143e051103930393c0e8c0f5f03da83db90f720f7a047f1167c13ae43bc050b81e213826107846efa1bc10d840d870dc922fd90ef43ff88c20872a03a50eb983e2c3ff88c16873403aa0eb987e7c100511cc8ffe04eb917e9085c04300219038e81c9c0e5f0399315498b3e0a170e1182b9a2b1c285e2fc4386d6b2c100511cc8ffe22f1a225c0e380e8e074f81d4908100816047d9167c38463e411d6eae7a56ea80e1a5bb60361cdb14100108e4885e07ff0e0548b9e45d943db293ad08d112f68bacc59f8ba9376f86090ffe03f545cda2e883ff80fd4dc628b980ae686090ffe1d730751a1de3343824b289683ff01fc00fe20e6e075701e041eec0f9607e301fb01fb407f2622cb11bc0ed2c5ac452721ff80a6c0a76029e060998a8a8da64503814041b0e07a247aba1c104d245fa60ffc0fff61ef916993bac29390a5d16968b480a178a8b07fe04ff813a8882008770f330a4e43ff0125809300a5e0298116548a8a87f24286076987ffa15888b0c857002b9116318aea072c03a643a0876b01d840ed00ec603b303ae9bad515e81d9e0ed603b081da01d8c071e03b303ae81cf40ae611fba77fa2aa915d48ae6873a03ad42e78390839fe173c100511ccc55f2173a10380860043204830241c0e6a0e7762a92143015cc09d605ef8eb7536b28a3726771745874b0401447321138113c0481024101d541d6ebe4105efb9c8839a01d500f9109e60e7243bc0e45079656cb8f178c7522c792c9c1005103e074056b7874290c1878687f3a2c687dd41ff81ffc07f003f8839b81d5c078103dd03dd80f940f9603f103f180fd80fda03f4b13f5160e0a4e43ff114543450c51d424c014c831d28769433ca33d90cf88b1b03320333c19ac07d447dba35b81ab60d7a0ad2249f83ff03ffd87be07fe1238903580fa895a488f50a4e4272814c089fe1a2843ff01f51879c450b058b87698200211c90ffc29ed423622369117c083e02c403edd371088a6328b07fe21ef8fff852721ff888eac4d7453d029ec8780871646c3913c109ca04e6029844d983ff03ffd87be0a4e43ff091c481ac44e1424c01da50fa887fe0ad2100a87c4e3ede0ffc07d44ad2100a888f48fb745870f89c3b4c1e6588021e3a149cc4a52269212580931100e899244ca43ff03ffd87be24710cc9a569224ac1ffa25f429390ffc0fff42720139409cc079943c721f510ae444bc03b4a1272173c1ff808d00b0e14f6b0f380838046c4e5b2117808c004ae07aba2cf809721cd644c7a31581b6e8dba43600361c0da21826481d0400452721ff81ffe8bc62248a125809380769624c213940fa88572890907fe07ffb0f7c48e240d60cc9a2c3a23d429390ffc0fff43ea215c8891284980298447c820022939890284e52201a2c3853dac3ce3a2b07fe20e69035888f48b0e03b4b0ee20f343ffd8846055a5fa622a3df2a41ff84b5007f2622cb11b40ed2849c0275438b852721ff808d00498223081e6509d407fe07ffa1f510ae408774e1b09cf222d29a490e088d8706d30609a22ac988a22ac29390ffc3f924273078e820021ff81ffe87d442b90215c4cfc841c020111051095c0b3e221da9a4917bc0e064703a1c110d8006c206c3837781c6c071612072149131fc1ff8886c0f57429085fa4e854293908c00b3e1315811b119d68cee43320333c0d200672220e910810a52441946c3838dc87488605442f0b5f47ffafd202acc3ffd112c8435269f0a3a0292090391b0e0dba03890263d0c6c8966486f04014e5b2104558369a4a149c87fe05070281c0a0207f243d123d5d0a3005210bf4a14f924d29a4a0ffc42e70ed307fe029c896a187808714438b238bd0d800d8703630366c0daa0db70370036180da843e503b4a9628472084714200a239908c80466024221045122d0eca149c87fe07ffa283887bc43dc42b907d483ff0215c3ea41ff80fa8840143ff02c3853da841c0208b0f3808d8846007aba12b809730f1e19d68cef4332019a40d58069c0ad23f4c8200a16c1131e898e420b04d60932428383b4c18e1197c0660191f15a48729099b860f0fff421a02a3c55f507361d0c293909ca04e607932b65c3c4c116010dc246a0d80f68a5142369a1b0e063846cb036f80dc4071604cd0323d17ee6e028596f97a0e00108d16b50522092b15a4870f07d603d901ff80fa88f7f050b03e9c0fa209d77bfb43148609079256cb8788852721ff81b0c0d9e1f1388e411f6e88ce2089249f83ff03e580fe48a167edb0a4e60e6903584b3ec02a2191a1990198e067906bb01af831d214d01948a19c50ce48ce643330333c0cd2066c067d81a801abe06b8034a10d290a50062e062f010f00800847245afa31bd1ffe880e421a02a3c0ab08a9b043d82dd908f8c355020aa2e6d121c0bee21a6855e820022d7d18de8fff441302e5864bc0abe463fa2b18158e195a08e497c6420023ffd086a17c142392293916be8c6f47ffa2a3c0ab08a9b05bb30cc8082a890e02430158514cc8bee02e48423c63fc100108e48a4e45afa31bd1ffe882605cb0173064bc0561462fa31fd121e0ca714cd0400452723ff81ffe8670069f81aa441ec892e049785f5008782906101d0a16487543071e2d08e6431c22f6c17ae3ae4484401c110b5c8b5e46c3836980e2d0c1a0f20be4b1fff1d7f424a1d809b9fa361c0e08071202d8231b90c6cc2ec217a816b916bcb71e438a21b001c2e698a0c708dfe4380a1b000d880714070d8323d0c98305a0c708caf0657016b92010182a080285b043ff0158884f28a7e054302a1c0a880b8703a483ba81ebc07b007c381f100f9007c907cb23e681f36040a020602dec15cc42ac07cf21432164c10017f28f92a11cc863844eb87c50752692e90f848dcfd39220d870647a38780e2407144717231b90d8006c4036481b801bfc0dbf0a5482d792a88899a061f24f340918a24a149cc2a8427201395ef743ffd142c42a247bfa15c8839a5692149c8fff44eb83dfd0ae441cd214aa14080f4c8b3e0467016b97c301602110c427f5236a331d199c86640667835b80d7814d0124f81f0529528b3e1211037f90d800d97037b01bf015b6a3a3088540d620153dfe8473218e10da20714203705b0431c21ff883cc8b86060b81838183c0c870322019140eb00f0603de01f300fc80fdb032081fc515cc07d6452723ffd0ae4421a427283cd920e812d2050b023998454c245024224b191bfc86c006bf8962808028fff42ae037f90e0086c006c381bd00dec0d9e055b811c508b108b6080288e647ffa15700da286d246d32369d0d8006c206c381b101b360dfe06f7036181bd60b5e52c502adc08e289160987a22dc082284400212856e847330884090886d146d321b001b0e0d9b06c32390847330810472088de46bfa24580d804c1a839a41e907f3a5690142c09d720f72213848da84280663a33390cc80ccf06b701af029a012ef436001b448406047049640d9ea0ff0927c1f74be274909c0358473229390a08050207a323d6908ca08c7202d24c1409088d870998249090a42087a1e6d0a4e606b100a87bfc85027c43050c031aa4b2038941ff87cd407f003ab01e000f0207ba07bb01f280fc40fc603f603f687e5c857009fa2fe3c839a41d103f921431ff7431682b480a1620a8c1cb8357291cd238c2399149c87fe20d1306c509d404e803c721e65818a884e1236a21e8199cc046608b0333c0a080502067b01e891eae900f602d2231c090a426e149c87fe08322361c1b4c070020d3291b5808c850204670f5783ff10358805440351f6f08e642d8218e10ffc23b720ba9031481ac402a03c723edd09d40b3e1f13a361c1b4c06d8038001c581c6e0b5a459b0166809088c8f42928125515ac087f0220832dd18ac062902e22257882eca58a46bfa1b050d8006c206db836d8097c263e7f3e11c208028a4e43ff0213848da847046672366d1b3c8d9f466781b001b0e06c4067b035fc0da20dae0380036ec82b4101060850104512be07a2428240b0847321ff80a6a04e803cca21e8201e843a0242942c8527216c10ffc0fff45e31047914de04ea027401310098c078e43cca10d8818aa46d4223021e8198e8cce433521990199e0cd6067d0343c1a4e0d3f06b7033d80d3c06bc03570403d156c0485028a8feac7f6e16345b9ea3edd0a0805d403d12171108b80c3b0238a27b9349c1b3a81e040c36082a91b5822c04706088a41e86cdc29390ffc40464232814087abc11c11b368d9e43600361c1b5c0700047322cf8154e0b5a607a9a66847321ff881ac402a07dba2cf808cc3e2742382361c1b368da6036c01c000d800b5a459b0166809089c73043f849583ff021384b14885a0262835fd0d828d86436001b081b0e06c906cd81b801bfc070a06d7836981b7c40c503c73035880540fb7606a900d446f4f9a1f7cc2399167c0b5a448b04f340908c0cc44cd211051f2c16c10c708fff42ae026b909b08c9e26af0fff421b40b283ff03ffd80e8078e421b102688164a46d6023011c11b368d9e43600361c0da20dae038040b09ecaa1611f1fc23990ffc246d4663a33390cd4843a03320333c19ac0d6e035e01ab829a0249f07dba2cf816b48b3602cd0121138e6125608028a4e42d821ff81ffe855c0443014100a0407a247abb01691b0e0d960467011c11b3686ce46cfa1b000d8406c406bf836380dd40dbb038481045116c095f04c722eec0be08b9e05cf827b9106e8519087304014473229390ffc40514282014080f448f57428c0256c80aa405a46c3836981b7c06e2037802668135c853e42910121108b2086e123b84718200a36181b3c0411445b0471825c81484131ca1630a7d07fe07ffb00a5808c246d201901e658008bef91fa302a382ad41ff8198e8cce433521990199e0cd606b701af00d5c14d0124f83edd7c4e8d8706d301c0011cc8b3e0232288e847321ff87cd0402a07dba2cf808c828917c4f3e4c1fff040142d8218e108e08d9b43672367d0d8006c20362035fc0db406de0373037580e2806e106dd81c24082284ae04c722eec0be085c502e710011136c099a025f226bd14ce0518051b8276c191e8c5609fd07fe03ccafd187feaa46d4663a33390cd486640667833581adc06bc035705341fc1c2d7d48e23ef91fa62156516ec8a9e4c7307fe1ff587f28232a3908473229390b6087fe07ffafe4c0f32bf964427091b5198e8cce433521990199e0cd6067d0343c1a7e0cf6034f01ab831d20ab61fca81e39086c087a0807a12140a2a373d42ea0feac4d2405c45fdb83edd0c3424d45fda231b91b0e07104713a36980d8006c60242235fc0da008c647210fff42a302cbc2af410050c340c6e43882389d0d8006c606bf81b41f11423991c0c870443600361c1b360dfe06d3011c50908845002d124818200a366d1b3e86c00362035fc1b760411425710109fc9213a9fb6c259d8a5c13a1fb6c1ff81ffebe4b0f1d0a4e43ff0139009ca04e60298014c40a5c079943c722858111cfe0a2b48fd060c708fff42ae0fdc1178c22f346c381b601bd40def055b82cf8481c86400292096c120da8568218107fe1fb601fc9747697327e8c3f644356276c90cc8069a02aca2a791c941ff87e98869a434e219900cd20d76035c8927c7e5e063247dba3d5d187e0521025c823387ea089fe4eaf86c19f12a23381b36927513fd0b5f47ffa15654af2855a454f1140831c21ff81ffe855c02c23f3c831c21ff81ffe855c124f83edd167c3e2746c381b601bd40def120722adc4b60864002b408f94836ccb4c319429390ffc0fff481f840a07db407995f87a13900a62052e050b096280fa8bedf5f56015c87dee0bc6134903edd7e0887f2434d21a710b080664033481ab01aec06b929b10a167e150b5f426122619096a42020ffc07d447ffa15c87dee3ef903ff03ffd4b1404e81f560fb7d1f6e8bc61349015187ce61fca0d34a4e5409f0a4e43ff0213848dabeac0663a33390cd48fb7427401990199e0cd606b701af00d5c3edf45e309a480fe494d0124fa14087d063d5e20c8a43606c381c000e2c96aa11cc8a4e43ff03ffd09ca0a1612c501f510ae43e7f5236a331d199c866a43320333c19ac0d3f06b7033d80d3c06bc035702ad87d580fb75f5781fc94d2437540238afacc0b5c8b5e42d081688122c3c560aa20c6e86ff21c010d800d87716b15a40a680fa7524fc100511cc94a946ff21c010d800d8703688367808e08471445b81168082288c609090a4e43ff014081eae8887023921ff81ffe887a023e212147d180b5e4a54816581f6e85460abd08e646ff21c010d800d87036883678090888c708e10b3e0467016b926ac8e420ffc0fff5f34091c47ce495a4059f016b90e008d871f138f9307dbc16102ad41ff80fe4a69203ff04e484b9884ea1e38878e85730f7adf24411c91ffe869a469ba1990199e06790339063a410f449121ffe96764433810d0086a04362f691745026129a0812ce3e4908010d3f4350219900ccc06790338863a5746c1610b3bc10d9e38c9a084d14203a142c09d70c6e8f85d20f08dde5ed286f083ff02b98757423990c7087fe057301fc41cdc078107bb03e581f8c0fda07dba2cf8142c3e2746c3836980db00700038b02d690b340b3608a40c8f86c3036780802a39052c524a18978047182d8218e1183c0c1f07ad22cf8119c05ae42c0a79886ff46375f084396d0e488e47459f0233808b8f81e7b5613bf7b310401447321138113c0e7a459f0127011bc93560b5d0e7a459f012700b5c8a16038024d55bb64275defe490e8ec1410050b60bde95ed882a18150e0e5603e201f241f360ec649d9812702b4224221e4f3de9450b0ec68c0da285875d416c10c70bdcc43070307c0c880645039d02de81f748ed6459f01270142c05ae46ff237fd0e0086c003610361c1afe06d106f3837dc1b3c23904ddba2cd8a904dc9c7b8abdc6050b01d840eccf686142c1c7a080288e65ed88f6c908620866048381c793254049c04eb82cf815b685ae456f22a980c04108842f712db9ed5bda183b0a275c09380b3e083c246282d745ba10ecc8dfe43802275c093806c006c3841911c0c536e276613bf0af8256840a78049c0c1321d7929b6693613ae0a160a6d9d8283ff0f6047b063d851ec7a2b9839b4f63452742c1debfc91d848e23d87044b2f4a514aeec7e149c892f7a0b07fe057307ba83ff02b983f141ff815cc1d5a080084725e578f36010bc0a4e47ffaf3f87a1837441eb6a295c141c372d42b9091d8112ca471763f3d291b96a3ffd7a7223095ea1219900cf20d3a035281ab01aec0ab605738690008e48b5f47ffa11f1332e848e048f8247808a805491e6ea11b1165c0676433c2199819ac066c0350035380d5406ba1e26015e529b08b76462d81755ba3c100108e48ceb046d211b108a808a6041d0123880a4100108e494d046bb21af11af4866406678335819d60cce033e0236908d8883a024724f3852723ffd0ae40896523b091c40ce0867143392ec7d0cc8066606678296c0a2a0a26028b01a141a740d76034401a800d6806b80ace0265c156c249f1e181ce4852723ffd125e04981b96a15c8796e04004ace063a548ec2639433ca1078923411c9149c8c6f47ffa1640164c0475047701f410ae43cf0044b21260162e1d9616be8fff4338219c50ce4866403330333c0d5806a0069b8569071e4855e42aca2fbc151e0b76454f100687ffa152408a808da49b70aef852723ffd0ae23cd0452f02838112c9cef6e5b3cc2044b219c939de0ccf06770395c0f6207d01b96a23690b100f9f445318998527224b8125e04981b96a100108e4885e021e0f2d879608b1749d704724637a1640164c25821bfa9cce923b3a458239229391ffe88ef023c011e4794885711e458225939de3a5e149c8fff5e46a2978141c073c458d83a5d1d34857202a3022590ce086714339219900ccc0ccf069d01ab00d400d37055b3bdd85272f22509300b170e790b5f47ffa3a5d0ae408964338219c50ce4866403330333c1a7406ac06bb01a801a6e06b8055b0ef752b4814d00547018c9291e156608e48a4e4637a3ffd4b503b6b450d8295c14b405150513014587868bc4642b8015c8333007fe03eb0f1640f020f9607ed0f1603f943e9dbb541ff8783e1f520e208711438921b000d840d870368852c80e00182616bd0ffe07ffa2fbc0954056048f90415844b219c10ce28672433201998199e0cc7033c834e80d580d76033601a800d540cee069b8f079e1743ff80e62075103ef371885afa8fbc7ffc1f401d2e0ffe1e14266600e62dc621cae371849fa03eb933268fa7077703dfc0fac37606ec507fe07ff0ee20780a8b1f072f83a7c1dec07b507c381f790fc007e243f201f991e7cb8f25db102b980a1405f609df84ecc75c8376f75c704004239231bd0ffc0ffe07ffa31fd0ca03be2444b81130113408ef071d01cf80e8c0749074f01d451d4e075643ac03ad908d40ae6039e2ef04163c0e9a49df84ecc0a8c3ae4098ca1658a46c3ffd77803bdb055b0d1e816bebbc51fff0400423922d7d0ffc0ffe07ffa10b810be071c071f81c980e520e5e0398a399c0e6c8738073b22b9877820e5a42a302af9155e855a45f7994e858d3bab83ff03ff81ffe8b071dd4a2a3c0a8c1997421701c701c7e07260394839780e628e67039b21ce01cec8e5a457304efc2884ee2a1ffc0fff5dcf84c65156c0599457582af9133c0415332f0400423921ff81ffc0fff42170217c0e380e3f039301ca41cbc0731473381cd90e700e7642af22b98277e059609d98eb90a46c100108e4bb84042f3b6d8200211c90ffc0ffe044b8113011340e3a039f01d180e920e9e03a8a3a9c0eac8758075b23a1908d4050a039e22c780938eb6a74e817c608e50fff5bb8215c875e88b071da72ed3c76c23b5f5d8107e687ff0a54c398c3ff81ffebb2d07eba3dec76a4089643392333c1a6e043e114422a6dd99c2939093025931daf3b0d1d6d0ffe1d9903f5d1d6c07e6073b03dec48e23b43044b2ed09d8fc964dd93c2d7d1ffe88964338219c50ce4866403330333c1a7406880350034dc6e7a8bae0cc28aaf87ff0ec08761a3b2d458b0731852723ff8162c07b61b8c2126100bc29390ffc049803b403ae80ed289d7057319f4820023ffd0ce086714339219900ccc0ccf0663834e80d1006a0069b8dcf50ab48559454782a784074100108e48a4e47ff0113011340751458f01cf10930139411ad04724527231bd1ffc0fff42c802c980fbc8b1a058f03ebd0eca8546024c128d83ff03ff875b28897071d01cf80e8c0749074f01d451d4e075643ac03ad915cc13b375bb15f40b6106384a46a52f1181e8c9a061b13a9850b82f7c13ae6a8e17bedfb20b60863843ff03ff8757e860e060f0321c16f4064103f8a3f591fce8fff42ae02b98142e0bdf04eb818d50e22871243610361c1c2c0e1a216707fe07ff0eae51fb487e8457337278200a16c10ffc0ffe1d542128409440721073f81dd01dee0efa43c0a1e19142e0bdf09e31f068200211c910bc040142d821ff81ffc3a89454302a1c1cac0e9603d801f100f8c8f9645bd8ea507cf411a0384672ae15cc063847ffa1570142e1f1404eb8ddbc38d89c9109749c8383ff03ff874fe8fbe47e323f3915cc16e8450b8275cd514e8e974983744044b219c10ce28664033301a141aec068874db04004239231bd1ffe85900593094202af416c10ffc0ffe1d31a397c1d3e07b503ef21f8974881f9a18de87fe1b8c2e93517be0e6e075703dd84eea8a17134921c111b0e0da60c13021dc132e07995201813a018fe86504b6307fe748f0a4e43ff0125809303a4203df07c503f9410f924c42f6c17ae7c2e0ffc0bdf073703ab81eec076942860906d34942399149c87fe07ff0e79d120c0e4e072f81cc91cdc847e073ba91c4740e892f024c014a814bc18e9438f219e50cf48cf6467ba14300cc806660667819a41a1e0d3f0348834681a1c0d3e1cf6210f82f9089970723292614860899f427481290095204ec0e8881c910c5008ce39ad0a4e4637a22590ce086714339233990cc806660667819a4198e06790342834e81a8e0d76067d81a200d400d37034a0e7b1087c099711442e6987234dcf515cc05d404eb8285dce4c100511cc87fe07ff0e665089c089e024083a381d3e07524757223ec1d6ea4711ce282b98739008964338219c50cc80666069d01a200d40373d42ea0285c271e1aa2356d0a4e424b01261bacc2939737c8496024c039e90a18288c11bd0a4e4637a22590ce086714339233990cc806660667819a4198e067903428351c1aec0cfb0344034dc0d28043e04cb88a210e84a40304cfa1345153604e9063fa12900bfc087b1caca27fc14be052871a307fe07ff0e4981fae87e607bd81ef80fe4a4711c99a10f808e48c6f479ba13a472aa089650e92813c0ce086714339233991536066403330333c0cd20cc7033c81a141a8e0d76067d81a200d50069404cb8900c133e84d1463fa12900bfc087b023e2e56513fe04004be0a29391ffc0fff454788ffc155e8b0f428083d6d097210ec49e3036e91b0ea3520800b861421e020984074293916be8c6f424b012600a64052a0c74a92611dae8679433d233dd0cf886640333019a419ac0d0f06bf034381af40a1612ce2da2c132e0d87021d02dd94806288542ea81758490431fe15cc13b309df8e4b9092c587e112c86704338a19900ccc0d3a035002ad8b1ac1001149c8b5f5bdeae03c6e8808964338219c50ce48ce6433201998199e06690663819b80cf20685068b01a300d200d3a06a381a941aac06ac06bb019b019f60cff034401a801a9c06b406770341c1a6e06a8034a0e3a12e8a372609bfa2dd90a0a38ed425a01305094a080e454f17fb8239231bd1ffe859005930abf87ff0d8a50f6a07de5b9607958200211c9149c8b5f4637ae1f513fe0a5f02940e2cd087c09d710ed0265c16eca40304cfa2a6c094838d142c802c9825225f06080084724637adc6118fe85fe043d811f12f82840047ffa2a3c104c04a911ff89cb80910943c1ba3a165816741c2305ad2a3511bfc8d87036001c100e240714477d047245afae054156c37185b9ea17500b62389b49a02100108e48c6f47ff03ffd11ce0877040722a3c3bce272e063fa2ff81676dd1e149c89d704cb8900c133e84d14252017d87116b88e02562281c298ce0ce095223ff0a1e1c6c8200229391ffea89a1c3fa281c15ce0c2e025622a3c104c28c039d31c6c5be2076185afae0b413ae21da04cb82dd94806099f4268a17500bec0400423922d7d18de8fff5c2ba2a6c0878087b040722a3c104c055842ea8e1850b200b260abd04724527231bd1ffe8c7f423e2122115740ace465337308200211c91ffeb8151b8c22ad8707a047c4ccba2478091c0a8f0948a20980952272e02cb011a809d81c6c427d01d85285e049c057306a885af4100108e488e7043f21008107404ac4a630e0cd08a411aa38d8876143c923d9d0a181a7544ab0400423922d7d18de8fff421f0e054156c373d443d021dc6b2a047c440722a3c264e8abe4ef38243818fe841545ff0133864b226ea1ffc07b503ef22b98142e09d73acd0a4e47ff01258125c092f024c014c80a5437f9450d01ed949d6850c04eb82b98ec1419c10ce48664066781ab01a6e17453b2b37eb43da81d950a18dfb208008fff435621ab90cc80cd6069f819a83b52157a13ae973218de8ffe07ffa63a548e20679433d233dd0cf886640333019a419ac0d0f034d034fc1aae0d7e0687034f81af437cc421f04db16e7a8ab6054789cb83bce0c7f45ff268b84cb813450bec09d71be1271b10ec2850c083225f7883c43ff81d9c8f2e42860d28883241001149c87fe07ff01ee81eec07e203f4a9dd548e204021bd4a1258125e049803b4a143026d80799427425cc82002239918de87fe044b219c10ce28672433201998199e0cc70342834e81aec0cfb067f81a200d400cee069b810f010ee041e09a7adcf50f32a1da04cb812140ba8099f5201831fd0ca0377802562285c09d009de0a630ddd81f6e8769526a212701b0e0da608d8240e8dad05d15b14c29390ffc0a070e8503d5d4c586e366edc664e14ecdd021ffc37610fa504015bb208e68e4b03bb80fa207b207d72dd81ba4c1138113c237a0f64dd5627e8dcee092c053c3847372703d901f441efedd261cf4dd5a1cf4850c1baa08de838f277f83e8b74986cda36790da086c006c381b180e280700071382d796e3c16ba0e58074c4eff0c6f46bb01af8fdcc11c911ee776e175e2dda2460853c364d08e643801d7785afad50c7ffc1ec81f4e0eee03e883dfc0fac072c03a603eb93330372f4eff065514cd0a76029e1a6c858b8ec782749f0982d8217000f3084e931bb09d731bb0fff45f78129826949dfd276613bf0c1324bcca88418e10c6c8c6e4657a1df852722839741c29390ffc0ffe07ffa1fa00fd28fd6039901d481df40f6e03e303ef86b6089ff052f814a014ae35f8421b0d84c6c8a09d71b5fa14105d542471044b219c10ce28672433201998199e0cc7033c81a141a2c0d5606bb01af80cd80cff0344034ddb72c3ff81e5c89970290896716dc413466db0b6481b6f224682fb0cf951b0e053843cd0ffe07ffa1f492b480a8f1241b6d4880ca21dc43b4099731c90b5f47ffa2a3c6c9005585123217600bb40bb76d3f33480c710714438b21b001b0e0db706c309628202084c944af812c17f243ff81ffea5a807ebada215d500b5f5238822590ce086714339219900ccc0ccf0663819e40d0a0d1606ab035d80d7c066c034401ac84d94b68b112322ebc0baa05d602b10100108e48fff5b49a21dc10f409ba4407211f1151e1319538731878239231bd1ffc09971201831fd0cac891f16770b5f47ffa2fbd3a9c3ff86cd20f2e575502259409e22884338219c50ba8066403330331c0d0a068804cb81345133e85f6025203ff81ffeb49e060381f490c10855942ac22c1c0a8c1a750fb30ffe03e922d7d18de8ffe07ffa15c848e208964338219c50ce4866403330333c1a740d5606bb01af80d1006a0069b85041151e05585b24089190bb005da054d821e8156c0b3b42e10fff45f7812a826941001149c8ffe07ffa14140a0c216d42b9091c4112c97450338219c50ce4b629433201998199e1312066381a201a6e06a809ec01305094c04a51b0aa246820023ff81ffe8572044b2813c451086704338a19c90cc8066606678331c0d0a068803540265c133e84a5040722a78bfcc2f18149c8ffe07ffa2f7c29b687d247eba1c110ae435cc0281028381b0e089643d4a3b391b4c067244670c2fc199e23b7469b816280ab485460fb30ffe03c6227586bb20a4e47ff03cb96bda32b956cba14192cd429391ffc0bdf0a6da3f5d1c0c87064281028380a0806c0036301ea51d9c8f3f46db81b140972095b12c5098e87ff026d86b6635c143e923ffd0ae42e8d43392333c1a6e318d02ad229391ffc0bdf0a6da3f5d0e088a0e06c383b391b4c30bf66290a4e431c23ff86572a59a432f032fc141c0c8f476721c595fbe8d8706c3258a87ff03ffd6b5ad3761ffc0fff5ad62baa1238c2d7d1ffeb4d944db0d3ed086c35615acba2ebc16ec8bef02e402e3c08e4887a021f026dc284c33eb423e24920687cd5e05d54d64e149cb50218df04725746a4fc40ce086714673219900ccc06690663819e41a2c0d3a06bb019b019f60cff034401a540d400d7b034a010f826808a4e428a8d495a88c11c95d542e8d49f8819c10ce286724673219900ccc0ccf03348331c0cf20d16069d035d80cd806a0035901a5029a035294d950a4e5a9ead5010a2a087704db8d55809a286884333019c5aa0c100116be8ffe07ffa2fbc448c8bb717550ba3562f68671433921998199e0688069b8267d082805580fa50b76493d93d397552e8d87ff03ffd5d50554e08e48ffe07ffa1f490ae42e8d4338219c519cc86640333019a4198e0679068b034e81aec066c035001a5026808a4e428a810f808e48a4e4637a3ffd156c3514452b021dc20328a8f098cac61d3bce090e063fa10550ca49a7a149c8c6f4ad00fff82002293918de8fff453325478147e0488463fa17e064ae04d2464ba209809e412b2147e04dc12018c7f8239221dc10f4132820330ffe03c62275869ba063847ff03ffd0fa4857219b4aba354b34865e065f819c10ce48c8f43320333c0e2c8cc7069b8361c1b0c07040a6d8bf7d4b140ece458724ef87ff02f186572b3e64b350ffe07ffa3cb909d22ea807ff0813c67d025a807ebad12466d28a4e4637a3ffd13360436044b219c10ce28ce645ef8285c0cc8066603348331c0cf20685034601a401a740d470358035d819f60688035001a50132e2403063fad23514b6065203288873109a2899f42fb01290693e89660876236e91b0e0c07070d060882ee210051ffc08860603818210fa48e1a454f0361c203286c806dd096704978841204c7a108842dc29391ffc3454055b0301c0fa4b45642ea0d1ac67f60a4e47ffa29990a2405150513013b068f005584547999782fb060885afa3ff81ffe85da054f013e4203287a945478148439d2855a59f2b3ec820022d7d1ffc0fff44b302edc0ab08559454781518160e080e43eca25bc49a887a946c3814841b7c06e4026604e185afa90947ffc293918de8ffe1a2582999439886541a07a2a6c3e9411c9673e293a16be8c6f47ffa2f1866868436044b219c10ce286724673219900ccc0ccf0334819e40d0a0d76035f01a200d64069404cb8900c18fe865019f588919175c05d502eb029390c708ffe04bf0285c4d94b3ff452d81345133e85f602520301c0c108e17470d21b001b0e071403890967044a28c8f4767218603710200e18dd040042392293918de8fff4527814800caa04d144cfa11f1159c8aba021e01221104c4066149c8ffe06038cfc9149e0a3e0268a267d0f5285f60252012e43222182208e48a4e4533219590a2a091f08f905851d9d0b5f42e30172026843ff867ba95a40fa5259c46c3836980de030bf0a7d0a4e4310828f827cc31bd1ffc0fff59ad0cd9866d2899b021b022590ce086714339233990cc806660667819a4198e0679034281a300d200d3a0358035d80d1006a0035501ad00d70069404cb8534048060c7f43280ce14671807a942908cec8156c0c0766fd063847ff0ce601e7eb3a50767296711b0e0da6037801c58617e24dc191f33a342c314d8823922939673c0a66428a97c68527231bd149e0ca710ed030bc62fc1001149c8c6f4513029994398899f432a0329c095205dc454f880e852721884147c04f9462fa299909e013b21ffc0a160507814241d9c87a959478f3f87ff01f49149c8ffe07ffacc690b080b07058703b394b388d8706d303868617e243a0304217d809a28abf428a859987ff01e31667acd0e0c708ffe053b81978197e0c8f43e921c5966348d8705870967076743ff812cc216d598d22c1c161c0ece431c228584b388d8706d3036f80dc80716185f8cc50668c865e065f8c8f923f81330180e61821ffc32b90f1905210f5332660304a2fdd25143ff817be14db47eba1f491c0c8704438321b001b0e06c606cd81b801b4c06c51991aba350ce48ccf069b8c6340ab48b0e07672c2fc142ccc521ffc0f2e50278cc69160e0b0e07672c2fc142c8e821ffe855a42aca95ad151c0a9e448d0b0748750401452723ff81ffe84960497024bc093005320295063a51d9c8679433d233d919ee867c433201998199e0669066b0335c0d340d3f0354835981adc069106670356c1a7c0d7a05ef8285829b68fd743e9238190e0ca49f02b901b000d8c07d946cd836dc0d8a258a19638263912cc32ce03d4acb481e5c84ba0208a22dc11b68471422f02c1c13eeac3018cd318d021f01110156cc73608028ffe025c825dc1e5c84114209136c8200210051ffe84a40257010450838080e4ce902a3c082a855a422802c1c238c29391ffc0fff5936227fc14dc07d242b90cabd0930ca76149c8ffe050b83f5d141e07a95950a1424142c0f3f47672b6711476096e5d6f0ffe04f78ca705b380a161d9d0a4e44db028ec5d1a843e03382c6f90cc80bfb034283459936c3ffd0ae283da08e48a4e4338219c50ce48ce6433201998199e0669033c81a401aec0cfb067701a5029a032764230011a908a4047c428f0299913be13e2149c8c6f47ffaba315b588a3e021a8114864bc31fe132c26ea1ffc325a0797225f96cbc2fd80964136a11cc8638451b028dc09088c8f42208169856f429391ffe85980517048884db324e85db82ebc2ac43ffd086a059802b0a1221192e854a05afa2e5c9ecc3ff81ffe856218f1a14480a700a36028c028dc1e7eaea807ff0c8ec3e9418e10c0413a94647a2fd85d481c52149c8ffe18f20ba350ce086714673219900ccc0669033c81a301a740d7603500359c0d280ab6190ba281c0a08318d076723f5d630e85f6190e018211c348d87100b906483ff04ea50b8a05f949c91de78200a18e1631885f618fe21b001b6e06e0070b81821182c860209d4a2b58191e871647172257862368d870362043b11b0c0dbf02110266851aa104608e488e64527231bd0c708fff436881c5009088c8f448d8194008f88c7f421a8192817dc06490ef3a727814cc8a8f051d82768edbcc774527429391ffc2eaa18bd01f49637c892e0497863a50cf28cf74332019a419ae069a069f81aa41acc0d3e055b0c6340888040045afa1ff81ffc0fff455f2779c26d8855e42cca17e508041a1f02e30787c2ad4ba350ce086714339219900ccc0ccf069d019b00d4006aa06b3834dc156c318d0200a2d7d0ffc0ffe07ffac61d0bec0608470ba1c310d8006c206bf81b780d9406e104cd026bd09b29b8042520106410ce04850208a779c0abc841c02cca17e562f685c6020aa2bac2ad4c6247ffc3ffd5d1ab1874547821dd8bdc3ffd0ce086714332019981a7406a0055b04e4855f49629617e909a1b0d268a20330602030004ee80800840142d823ff81ffeb14f02e22ba9d1c0c8704438322b580d800d87036301f490dc00dbe036282668135e84d942520106410ce0411420e09a28101c8a8f052723ff86236a58a04ad83b391e7e8498045387ef044b4c5290d80095e189eade58ba284c286db81b800802895e16f2a43b1272a89af42110105813348411482e0dbe8200a29390c708ffe07ffa35fc0dbc071412c502668191e87d24767226bd0dc286e243610361c0db80e0e0876210880822841805d3a30e80c30061c079fa3f5d0fb28a070587089c4a60429390c708ffe04bf0b6e81e5c84e517ef8c25c6200895e05fb013211b6e86dc46dd21b000d840d87036f01c500dc20e1a04cd01821135e8a37273704014473216c10c708ffe185e8bf801d9c8a160264a36dd0db88dba46dda1b000d840d870362035fc0da206de06ed038181c1e0714038d01b280dc206f0070d0367c133405c4585f8c33d17fe0c8f451b82fdc213c853e426ca6e01095c048a047d0104511b684650a4d08e642d8218e10c108bf70647ac3080a7c8a36024221698196e8bbf4cfb0638432c02a982f1423990932bf96149c8b5f42d823ff8093018e94767219e519ec8cf7450b01990199e06690264abd9c1a7e0d5b069f036dd1b7486c006c3838181c3405c442ea02dd90c00060842fb03ff81ffe8562055b01f49151c0444157d0a4e47ff03ffd12cc306f4497812600a5418e94767219e50cf48cf74332019980cd20d3f068b834381a7c099604dd210f80890044409b622fec156c041218398bdb50d800e1703e921821151e762612bc0bf60808248dc304423990c708ffe17f003b39142c305244af02fd85bca9010429c0299c146c0a3706dba36e95e8286c006c381b441b5c0714070d01211191e860844638196424ac100511cc8a4e42d823ff81ffe855c16f48bd9c0f528a3b18132299c5f2e84ae17b6abf910d800d87036481b801b7c06ee06f5037bc13340ab718150c0b00b88addb421302b6d15be860206070149911f46e020b608bbe5e8b08e6431c21250196c149a11cc85b0431c23ffd0ab83010436001b440de806f6070301c505c3a8ab702e2228d8146e0bbe02f081211191e85a615bf04014239223990b608fff42ae036dc1bbc04ca42570bf911b0e0da606f5037bc156e2fed02e22b76d084c2e8d4338219900cf20685068b026581374887a05fd811f15e880adf42428b7fc29f423990b608bbe02f08bd1015be853e4248824d8242410050b608d8603822f6982342fcb8200a16c10c708539053b81978197e2de50647a1c510e2c86c006c3836dc1b0c07040264a13290b88897a51c905b057b1a299c0a682de517b38becc09928db746dd21b001b0e0e06038a038685f741712148c323e0c708600030422fdc191e8cb60553267d8527216c11ffc2de903d4a14045f2e84ae04ad8bdb51e7e86c0036481b805f1693a945df02fdc0b88870456eda361c08380dbe1746ab6b113340485370104ca46dba1b710d8006c2036f0bdb50dc2099a084f026b910dc71ce0b608ffe02570256c1e7eaf6d436001b801c2e070e03880182117ee04d617bc817115d042f711faf08e6431c21c115c9a8d870242836980e2c71be0b6085e0031b2b93831a410050b608d7f07030104512f417120ae019cb17538bad8264c29391ffc2f094537028d80a300a37079fa281c11cc85b0431c23ffd0ab82f2157968bd0427522f44436001b440de806f6070301c5009088ab702e22323d0b4c05e115bf0db7070b88810265410050b608fff42ae0221816ee095e05fb013291b6e86dc436001b080db406de036501b84097c899a0407a3a1831c2b7a512bc0bf60265236dd1b7486c006c381c501c342f12191f06384264a36dd1b7486c006c381b981bac0e06038a0386813b60c8f5788a2fd80c0418220b608ffe02e22bc280f52adfe17410fd7831509fb8473229391ffc2ef344ff81404140e2de503d4a3cfd5bd2095b0d09a13255ba8848906dba1b710d8006c2036f01b8484743ff85ce00fd757688baa848e22eeb176e87a987ff0283c5ba884850aa8219c10ce487d243320333c161c15a40663834dd277c3ff81ffe89ef03e922c382b482c8f13450ba352032867245479d14852723ff85d82895e05fb0b795141e050903d4a3cfd14762eb842b8030591c2eade00e190a4e47ff0ba8d141e050903d4a3cfd14762eaa043b8ba31746c16c11ffe855c0c95018291c2e86c0037a03818156e05c442f0856e87ff03ffd0ae41f4a0b6086000eb113a988de0c168527216c11ffc2e1d56f481b000f528db7070b828ec0994895b079faba080b88addb420e0ba305d1a857003052651860b44e4844b429390ce08ce656d6219900cd20a2706bb01a5029a0299a16be8ffe07ffa17500c00060a42b8091c40fa48b76454702c382b481cc316478156908d888bf4a0f08e642d823ff8142e2de516ff2b7a40f52ae1d436001b240db20db70370037781c2e070e0388013290a7c84ae04ad83cfd5c82848502448b9340b88860002f0018210c6c863445fb8162461f41c115bb68d87020e036f85b58099a0aa8213650ae00bf709d4860a8200a23990b608fff42ae02218127484911714817111c0e870456eda1b081b0e042606f7036f81bd4099a055b86e0115be8c0e15b704014300025e8352686084208a1b051b0c86c206c3838d80e2c6dae080288e642d823ffd0ab80d7f036881b780de806f6070302668156e05c443000178412f40adf4208a12b8099486dc46dd21b081b0e06e10378026b90a7c84890248848482d8218e109928db746dd2672d0d800d8707030383c0e28071a070d017110c00060845fb86dad191e8acf065785e282d8212f012ee2ddb0b89095e05fb013291b6e86dc436001b080dbc06e104cd09af8200a38190e0c86c00363036dc0d8a666a11cc85b0431c213251b6e86dc46dd21b000d840d87036881b781bac0e06038a01bc00908899a029f26e4909200bf705fb027f9191e862a0b890a4e47ff026d85b2e89ff050b8283c142c0fd74767212605b381f4a453893a25acb04724338219c90cc80ccf0663819e419dc1019423e2229ce27c10051c2ea78e4360021b901043ffd0ae40b0e042b8b23d4f6c29390c708ffe07ffab5bd4b348cc6032f032fc1f9e07ea039881cc80ea2075203be01ed81edc07c503ef03ef8191e8714438b21b001b0e0db71179892f11d9c87d2442701260141c057205870a7b508382c8f4d109cb68200a23991ffc2d5a161ea1138113c07524204020596b1416c10c14ad3d182d225646c3836785aba8b1711bd088603640216d6a3c12580a6c0538162203ff85a76884e16a601d481edc0fbe164003b3910ae1f4a09382d3f16a2a39e910ae1d321b740704333f24bc46c383698304c8761442b87b283b32215c3e8c2fd80c02171208028a4e47ff03ffd5a308b1f072f03a780ea0077a03da03e181f7c87e103f28b15909380766450701f450ae40b0e14f6a107044aa8ae60cd8272d90e188e1a4257010580d840d870370ac4687ff0b44d1d3e07b5164087de8473229390c708ffe07ffab3c914340511039301d181d1e0ee607af83db90f720f7a047f012700ec287b242b90b3cd141c0b0e14f6a107044aa8ae60cd8272d90e18927426e51c130f7d0ffe16768b3a91cfc2c810ef90ffe044b8b2043a8c10051ffc2cd943a921020102c049c04430895515cc0e17470d2672c0d800d87070301b20e5643ff859002cb2564081ed80f8a0a4e42d8218e11ffc0fff47e781fa80e620ece43e9215c8180e0440163fa72d9141c0b0e02570a7b5591e84b90876236dd1b7499cb43600361c0ad40e06038a01c681c3417ee0c110ffe165681cc40f6c2ca50fa518264368a36990d800d8706db81c1058a692f21ffe8572052723ff859020fcf03f501f141d9cac7f450702c3853da841c0e5b212b8591e89ef025c843b12dbc93c81b6f0ffe03d4aac0508c0046c4675a19e10cc80cd60356035d80d7415a41618255c94529f09824ca828831c23ff858e28d8706d3038680e2c1826060383f5d0c108bf70647a2d1d454c10051b7424bc563121080396c8c07025701058131ea25144bb026ec17ec1b480c110c07162f212b812bc913e0802898f5128a12e817ec1cb64304210593c743ff81f7c9c231f9d06d1436921b000d840dc716248263d44a284ba05fb1b9c82d822578130e5f7644a28bf609b50401447323ff808600431039929e3912ac100511cc8ffe1614a10c410cc0906048381cc9180e0ae60c9502cf856f42d7d18de86210311031fd0c242dda119ca2721ffc2c1a52ce2361c0de00700083c0b07d1f7c8b174b2f292254958a4cd4b14a9070e0d08e6431c2b01d143c0a1f0288841e11bbc8ddf437821b000d840d8706e301b841b7424bc49b906e40e5b42399149c863847ff03ffd57928b1f0593816501cbc0e9e03bd01ed01f0c0fbe43f081f940ecc849803e8a15c810ae07d1512c2beb8527228384a2825184b3f0a4e45afa3ffd579e8a0e05870a7b508381cb642570263d097207a84230011b119d686784e61a199019ac0a8e0356035d80d740b764ad2053400c4418ca1f9c8b1605ad21c050d880e1b44ab0a4e47ff0a489109c292b15bd8ae98574084980299029780a60075c076721d800eca073c071d81d880ed40ecf0763a91c431d28679433e2199019ac0d6e06bd0ae712b4828fc524f816203b243ff81ffe857002b908a7157301f4a1ffc2b7f07672ae6c54703b5e18b428fc55cba361d54b418e10dc406f0070d01c580e32229c5499a917c0b540e064382a1b000d8806e9038701ba009dc2b5f15a9a28dc17ee0c9f42c4061e87ff0ad5d0ef8ab55552d040142d8212e40a4210ec425702578396c84200e7d21b001bbc0e17029f21350134c04d5144c218211b0e060126790a4e4637a14a40a5804f944f3a18855ac410050a30095b04f5a263d105c04ba396d0c2718ff2b5143822361c180ea3b2191e843a49c5040042392293916be8ffe07ffaa4cd1b0e0d8606e781bb01c1c07081592229fc0a800541039401d200f5c07c203e2a3df9564a8a0e058702abd0d348d36434e219900ccc0669033c81a8019de046c446d21178513807a5445f811f1086aa32654701f3a1ffc295055478ac48562a2b1c158d2aa583ef43ff8552c1cc6149cab1042808281c552c807e160e0b0e147b1fbe87ff0aa583a8c10053bb62add420e01045095c041804c7a894509720bf605d3a184455e4aa9607ff03f3c0fd407a94230011b119d686784332033580d580d76035d0569029a0319a1ffc0fff554b01fa81fae87a9430d030d808c007d9479fa11b10a8c04550675a19d90cc8066603528353815ce15e64bcc2a9a154b03ff81f9e07ea07eba301c51ecaac815660aaf00f5284b90290872e042e85daa1ffe8867021a010d545fc10011ffc0670433921990199e0cc7067701624101c88da422a07d98200229391ffe8896511f814b0555c046c4675a1990198e2aab440722a692b643ff8117e1a08401d04004239216c1198e066e0407221f90824091b0247072d93ed6a8c8425d02578187e05e20b890ffe154b03f3c0fd4a7b608028fff42ae0301c15cca5261ffc1f091f9f0400452722d7d18de8ffe07ffaa918542685f205f3818f818fc0e660753031d81f9eaa47450702c384a30043c15282a9b50ce086714339219900ccc0ccf066381a8049de880e42ab222d8527283d90a58087b0200211c91ffe99d20d040a9650cc80cc7033c8203908f88a8f022882af911b494ab0d41047247ff03ffd19d60d3f035482369157e890e0b3325460ab3047247ffa19c533ac98994333010d4121e6e4e54703f7a16be8c6f47ff0183018340c1b063d031ec1cde0eaf02da01fa9546e0fe6458b28f6852722838161c254f128c0236908782a1f14ba81eb1544e20f6511f814c4400c92ed0c610a4e4338219c90cc80ccf100321ae014ac18c208e48a4e550aa2a68471a852c02430162041ec98990fb91b8802c407dc82002100508e48a4e54f622838161c29fc02362226847ea29f65275810700a9c04600208a12b8131e84b907a7894504a30156619d68cef4332019a40d58069c399d04724637a93ac53da85900593011d411dc0c774b1325e64af30a4e47ff0a749160e2956039881d440f6c07de07eba10f04bcc259f541e8293916be8ffe14ea22eb80aac225042960162449f61f661ffc1b88401d0a4e547b01f981cec0f7b075b0a5d41eb68501021e0100116be8fff54db8946052e4a59f454d02eb80aac22fd1297072d9101c84ba021a021ed4c9416141f76887b02002100508e48a4e42d82674853248976025d0261c0b88841142e282fd80824041805d3a20390c220c3b0663a33391e8e86640667819c019fc068e067b083d912ae047c4296011484f541001080284724473216c121d884ae04af0256c396c85c4510b23d1d108c060102f1218a4148e245602422121408f88679467b21990199e0cd706670a388407412e40a4228e321d90400452722d7d1ffea51812cfa2abd151e0a8e04072331d0cca86684332019980cd2067006758a37119d40691068d883d908d885d605d7814a4513e94c6160e295352a50b161d6d0b161ced2030458b07e687ff01f4908028fff42ae04fd0180e22554c950385d0e1886c0036101bd00dc20ab7149e072d9084008460add0401425701058131ea25144bb02fd8330889bb09b10e1a1482a180412ec0608487622fdc09aa928a0c708db746dd21b001b0e0dc6070301c501c34a4620c70a4bc46c381b901c3407161487a36dd0d800e061482a180412ec060845fb841b549448c8f4523a4e38200a13250994999f425d012b80e0c8411436306c58ce9249c837101bc01c340716497f0a4e4281014101d7e9cb81d7d0ffe0f848301c51d88ece46c3a59c86038a3b11b0e0704038908779477c8bf6038a246f0304418e11c340716030422fdc191e906d4220a4e28257041184af221687ffa1048151e08a7020aa1290fb5c1ff80d3406b102f4055985272289c08a48c22082c136208008a4e47ffa1398133e84d14413017d809108596055d23e28487055e82d821a000d2009f744b3012e1131e85d4333705850af3040045272203933a48cc74332a19a10cd4891b0497019900ccc0669066b019c019d6069a034081a441a3606ae0222a884831c21c581c6e2897191f0b570c1323699349a8d87038214db822f022fc1eb69cb804eda395829b014e1449c888831c41894be8414d80a700a76049b9c1384ad89ae86c3836980e000484459b0b5a86cda1b410d8006c6070301c501c4e8efa49c4903a08e485b0431c23ff82928268a0bea010e8123c048e1412a2c1c50e68b86064383f5940563f9e1ffc2870540f87e88200a16c150a4a8614250812880ee80ef703b721e191db48ae605ef8285c33288a72405c0b16073b83ffd162c0f37475b82b9833e8846812c8a285827f085460ab2224b87ff01cc80ea40efa07b701f181f7c0f2e47eba1e31180e0a4e47ff02f7c142e283b10b62361c45e60ece423621404140e807e149c8ffe029b014e04f1c060845fb073e90d800db7141403b3908d88501050381ea51e7e84b904ad898f8473224d821368bce1ffc280e141001fa00e64a00e503c8ae631bb040144732a00d1036040e021902418120e0e77472321c8915cc0bdf050b86d650a7088b20b60863847ff01838183c0fd6479b23f9d17be225550bb8c678200a23991ffc27f1440f0207c0902048203a923add0e84874045ef8285c44aaa22c429b014e13c743ff84fd427e443d801f100f8c9f2d1e4f0ffe03ba03bdc1df4876e4f96078693be89e1c4f92a7dc13e8a3f3915cc1aa22dd108e6431c22878143e07be43c421e4915cc0c0705ef89e3830549f3c4eee3cde38469f364eee1d7a15cc277f497304964af9429390b608ffe07b703ef81e5c8fd743c622f7c180e27ab0f3ba361c1b74070403890419018dc86364767230fc42e807a94280827dd12cc04b844c7a1750174c1712149c8ffe029b014e04f1c060845fb02fdc39f486c006db81c400c6c8c3f13ca09e5c0f5289f7427e21400276418e10c4c1a8f42e905b044b3012e1138e85d4126f0dc7870ba1c310d8006c20e7d21b8417ec4e561ffc18190c1281f440fa487b213bfa69707d744ecc24b2553a1ffc0a1703df03cdd1fae8fce05730301ce89c1ff81ffc07f003f881cd81cdc0756075701e040f740f7603e503e580fc40fc603f603f680fd287f2450b89c3509c82471020021ff81ffe84e8027501e650f1ca68a021b02039087c9d4a0b90134a149c8b5f4637a3ff81ffe9993454784c9d4e56087a044b214c80a5418e9433ca19e919ee867c4332019980cd20cd6034d034fc1aae0d7e069f035e831be1de7055f231fd17de0b7645ff09a2d16be85da02eb055882392293916be8c6f47ffa19c10ce286725374819900ccc0ccf033c834580d2c0d3a06bb019b00d400d370c6f815613bce0abe463fa1549147e05d805dba6ce826726938200229390ffc0fff533f01e6509ca247113450203908681a28137aa60990da28da6436a21b001b0e06c6038801c101c5e2692477d0a4e43ff03ffd4d8c8bc6021f0664d151e132753748225909309a3208e48a4e45afa31bd0ffc0fff4338219c50cc80666033c834581a740d76033601a801ace18df0ef382af918fe85c6051f82dd90bf28baf02ea826e910f404ce1349900f85afa1ff80bd485b117ad043e4d8908bf08f90a4e45afa3ff81ffe9993454784c9d0b2c269d043d02259125e052a0c74a19e50cf48cf74332019980cd20cd7034d034fc0d520d66068b834f80ab0855a4c6f8779c157c9e1f42cca49ed343e8bb702ec013384dd419c9199e0d3702ad29a3c4d24262a459f0361c0e002d6a121c10560b608bde05ed05c4870321b001bfc8f064b981da61676195a198e8cce43320333c0ce00cf6043d063a511e42d7d09848986425a120c84db267887ffa15700de806f6055b8adf82d821ff812fc263645ef02f680b8887d447032381d0e088706436001b081b0e06c606ef037f81b8e0e3606d3036f80e2c06c50c13068a008008401452721ff81ffea5aa42b1098e44c82078e426601398086c08964338219c50cc806660663835d80d40080e420902a3c0822a4b6425d011000ad2138a4c7e85244b630638429f228dc191e93be02d0a2178527224b8252463a6149c87fe131821258093025cd0ed307fe03ea29861160e262212ea01ff80e24106410ef231b90ed2861a02c28fb78c1321b451b4c86d443600361c0d8c07100382038bd1df41ff84b9c076952f309821304c86d146d321b510d800d87036301c400e080e2f0d1423be82b1068a00ffc0fff52f4297f90a8c055607dba97592e44100516be85b04557a2eb847b2a5ed46c3836181b740712117e8104518dc84ba04c7a2e990ef43ffd0ab80dea06f782add2db476c84bba156a08e48a4e434e2813d0cd2052e0677811b1091c941e16be87fe07ffa2a380a8c0b7647dba175049a88d87071b82cf8481c860502922217824e02c7820c88d87038b0906d20f41ff81ffea5c2454708689449817a208008b5f47ffa2abd0d348d36433201998198e0d3a035601a80c7842d7d15340bae11eca96c0167c903a0c70864003028168420da844115bf08e652d2063883ff03ff827f6259a0fd30b5e42d7275fd148e05242037055a42aca2a6d0cbc36184b1492f21ffc0cc603308fd78473218e1164e059416b50ffe058b8fd787ff096341fae8b1b1f770ffe02c702c783ecc4150200c2c38149ca5820e67294593a4a84e63b510fff434d234d90cc80666080321a8008680a8f0abd0400452723ffd4ad68bc70ad221ab948e28cd60273019a84704080e45478aaf820022d7d1ffe855a42aca2a3c44e0880e42ed0331d199c86640667835b80d7814d00c6506640334833580d580d76034e01ae82b480b764a68015650bb418ca149c8cee433c2333c19ac0672035d083d90a6218c208008b5f4637a3ff81ffe8aaf4547820390cca866a4333033580d480d5703570569117cc0be7031e02b3910f6167a460c0462427604f9852722d7d0ffc0cc74334219900cd206700675834fc0d620d1b107b211b10bd0852c02d90171844a6a24844ed222fcce9410f010f6941e399ca18f0ab3040047ffa2f1c2b48a393035621ab90cc80cd6034d019a8155e8a8f2f830400423921a690d38866403348331c0cf20cef0407211f108a2236a16be8fff5238883d916ec86714c4ca1718dcb411f108a2203a151c05f61737040047ffa15693a3676a608e48a4e447b81d810930776e249019c20cc8067931d309a724170dbe037201bc01c34936e0b8886c21c0f051a0a7d0c060292092790c1092310a7d0d1e43330d3682d821c10d37c2c5c1ffc073103a881ed82032a0170663a33390cd4858a07eba1990199e0cd603eca35b80d7806ae493f05b04a6d8917c2e2436181b7407040200a16c129b6669618de8fff520722d690ca00596063fa17e02b0c100511cc8db746dda1b000d880d7f06cf88e4108e28464023312c583781db58238a119897841610a6c430180a48271a151e055842b20779ce72c1001149c892f052d063a50cf28cf6467ba1990199e0669068781a68199c0d0e12368265c2f90899f521821050153615621674195a16b485960911241b08322361c0dc406f0070d01c581c6e91aa4042366e2b4886ae4b3a233580cd491b61ffe9674421a010d4bde410010850042a101d05b0431c2917c0b888601030422fdc191e906d42920169521cc18e117ec095e030423018191e8a37029f226fc854418e10da286d4436001b181c2e0e2f4877040142d8218e11b0c07040384010450b88897b02aa01804138e85e246e32371d0c5206c003610385c0e2a15460c11241b29b70629196f1ee91db50c3f13ef06d146d321b001b0e0db70c71906485afa19e519ec8cf743320333c0cd20d0f06ad83438478a2dda24f60b7645f784d0859f0301c15cc12c33fc723be51d7a11991e0423991c0c870451dba90110d800d870232021681b360da6024221160238c23990c708da6038001c5816b48c8f459b84235148e121247f81006149c8fff428b017e0268c29391ffe85153465070651dba1b1808cc06c5082313b3092c964382002217823942b98167c13b3092c94ce85f7849d826847c2529b68e06438221b001b0e0e17038b23b18523811900b4012560e000e1a05ad2182116740bfb159d0d8703820536c83241001149c8b5f43ff03ffd0fe0078e4273010d83a4a089645bb219c10ce2866403330331c0d0a068804072265c1ffe8bef025504d0859f0b5a8713a77011d7c16c10c7086364637231380c4a1b9e0b890e06438321b000d8c0d9b0362a390857304964a88410050e208e264713a1b000d8806c606bf836ec0da00411442d10528232016802c0421bc26c4100511cca3904232011980908906d4208a28d810dc0bf7451304b9029089fa82a723828200210791c1410053f80105308e1040047ff02c1c450a236d07e781fa84510041e07ff01f49080087fe07ffa89c10bcc05560ad221ab11ab686ae43320333c19ac0d3f06b301a780cd4080e421a08ab431be8b2240aa233351a128b1829b68e064703a1c110e0c86c003610361c0d8c0dfe070b837b81bd40716036282b98455004004200a18e11ffe855c02b10301c15cc1b0e0304a2adc15b4856e42d081100191e8bf710f601045082478f60ccc0d2e0aa50fff42ae01cb01efe07d10a6da381d0e0886c206c3837b81bd40ab709fa0301c9d54100108e48a4e517708c500aa093f4034b234b91a5e8698434ca19900ccc0ccf0334833580ce00665066f81a480d04080e425c04b010a52043a043f2123809f0194945db040042a8a1a591a5c86640333033e80cca067a0407268dc0b103e7e11b4948e13cd04724663a33390cc80ccf0675833d811b4845208f9040045afa1048095c080e5128a19a90b8a0cd603570b768200a36181b740704082a199f9163023991ffe855c060382b9844aa8e1743862386d0d8006c20362035fc0da206f4037b01b280dac06e1037881c04361c22a8055b84da115b4856e45a701688088022ca447d887b117ee0a37453d0401515208e68ef3817e455f41001149c8fff43e403e684510227042f3015582b488d5a4357274950ccc0cd6029481a040d22066a025c020390868043a115682b99156415910b4c11c93a2c9949424704f88473218e1164e059416b719b04208a1211105c0416028e091a8dc0226f829f418e11c340716030523059180c551a08028c07112aa385d0e1886c00361035fc26d086e10208a2fdc146e04ae09b50a4e45afa87147ffc1001080285b047ff03ffd094204a2077d23bf81e0e225945e303bb944e0883e058b816201d748778423621518e61c1001149c8b5f47ffa76c816ec8a8e02ad21a691a6c869c5027a19900ccc066902988331c0d4006b90633220390b9204344491098f46dd2361c1c340c070573060a9123a203858b0786912505b087ff0805d0b121a220fb306640d63202908030dba03821dfe910c0fff9121217e85afa3ff81f9e07ea16ed040042ab0107911dc29390a52051e0ce90896820022d7d0ffc0fff42b1015490d2c8d2e4332019981a7e06b10332834ecd0b410d055f418e1180e0ae60d5102d790c148e1a499da361c19344fca0dc406e4037801c5844368a67029219cd831c227193b7014fa3bd82afa0c4a32de080285b046dd01c1020c805c44ccfa180412ec098f4257072d908401cfa4360037781c2e053e426a860890da8873143a48bdf10f602c5843dc21f9078b81c88f84c293916be8fff4273010d82ce821f043f0887685bb486e10e427c260e7207e53e130a4e45afa3ffd0ea8075910e28740831c21bc01c340716029f218210a346e761934323e0b608704038906a1c2e2429391ffe84e6021b02fbc112c867050de8671852722d7d1ffe8fde07f3087143c84293916be8ffe07ffa3f3c0fd4078c4273010d82ce8089645bb219c10ce28bef0332019980d0a068804cb9d888200a7c25081c7c7e1ffc099b10bfa86204358a17b47ff03ffd0a8c804208008b5f47ff03ffd43360fcf03f5085b5151c05554317040045afa3ffd198e06ac0407215285bb486481f9c0eb707cf1f1f85afa3ffd151c055502a7218985ef87ffc40bc863a0a9c76ca11cc9f1f42401f1785bb21078ed9476c85bb43ff81dee0efa43c327ba51ffe8b1a03bc21518777485881ddc0ffe10bca66603e942f7c7d741f440e9885da25421c4a42da8f7f3e3f05b0425c8313c3336263e0cac1de718ff06641a7f0ffe0fa508670ce92246cf3bc2d7d16ec86ac4332034fc3bce8012246c1bc208008472452722d7d18de8ffe07ffa811114740529052b0813c0ab48b070fff87ba440d0854e0e928833917be20f64338219c50cc806660663819d00cf206800348035d819f606a006bd8203909700434108e084d01f9e07ea03e302dd93b6620fc0f530472452722d7d18de8fff5083239580f900f9a05bb282011b0e07120637218d90c22062803d321478147c047c463fa2fb80b30325e0802847244732293918de8fff444f0227c0ea807590d47230fc0c500745428f028f813ec847c463fa118508d2059809110472452722d7d18de8fff507921cd00e721f6c45bb21478147c047c463fa2fb80b3015861ffe9cba444b210d0be2c100108e488e647ff03ffd0ce086714339219900ccc0ccf0663819e40d4006a8040721048086820d5423404191161e8d870f99836980de0047c429f2246ce67c72d909742080504e2361c12bc0dba131f0400447322d7d1ffc0fff42ae03f5d1d6e0e7707ef03e781fcc0b7642e28827129b68e06438221b001b0e0dde06fd837f81b4c053e451b028dc0a30048447a3a246c0b4019d205ad222590b3886704338a19c915d4066403330333c198e066c035402039161e8956045384158200a16c10c70a08046c3836e80e08070808320667d0b88860104bb01789131e86290257072d9084009c74e7d2371d0d8006c206ef01c540a7c8a37191f08e6431c23ffd1b4c06f00380038680e2c053e451b028dc09088c8f448d81680180c19d205ad21821112c859602fb019c5251415863e282064075b839dcfdf43ff840be075203e308170527481511cac0e963e131db30fd8a147840aa05524ce904e7834b410782004301c15cc100b4d51a48d499dc3ffd0d348d3743320333c0cf206720e5d0225925800435332f200d4583815690d348d36434e219900ccc06690663819e40d2c0cfb0677880544066a01c0f0d0ffe100e03f5d15cc0b1734750ffe03e323e79163c0ae634750c0705730182933609a3a470ba10b010b406c006bf841187ff01ea539703cfe08008552441f011b0162c0ffe02c60ece820023ff80a9c080e4d1b863cc1fae85890fb30ffe0fff87ba43fc2875907cd07c7c3f541a000d2073120ffc0fff469f835980bf2765a080288e6431c23ff8164e059402ca81cc00ea00ef703e203ef911fe0fce45ad22f7c1bfc870043600361c1b3406fc0703036e820c8199f42c0276ccdc0c301c15cc2b6a16be863847ff07cad0cc80cc7033a019e40d000690034b01ab00d6a0d76035f07cc43dd21f140fdfa1d490ea80eb745bb2301c15cc05c50e7f82d790c14933b464d02fdc3c5031ba085811c23f5e7ee21ffc1f091faf04154338a19983364195863fc10013e368552441f820f809f01db307ff07c7c3d4c100108e488e645afa16c11ffe854e0407212e0082404340fbba11783ef00e7707ef07db516ec85c50fc4811f1123608bf076ba41911b0e0da6070d079dd20da848445fb812280c1088de43008366d24ce171208e488e70230a11a008a21cb6425d07dec1e8e895604f3210551a3e866919b7095b0d09a291cfb5c7d74fb6c11c93ea086a143512333c0cd2067e043d868dc3e7a11f210f6118a3b661c92396c84ba04c7a1b711b7486c206c381b840de00e1a0836a2fdc146e1e70213d0b5f4637a18e1398a84f9431e01940187e0b76431b217140e20939a3c510472452722d7d18de8fff427c0311c10f6047c4f9987cf5199e06720e5d214c40aca056602b201958f9b43ff819dc0d37035401569161e845108d51de7055f217c863fc3ffd165e74061ffc0e56074b01f191f3c8bdf3e130400466b819c019d6068e034d034fc1a9e06a906b301569083c7c0e15cc0c070c9506c38e89c3ff81fae8e7707cf02cf815cc0c07270f05b047ff02f7c0bdc05ec07eba3adc1cee0f9e02e222b989dfc2b98180e13b30c150ffe077d22b989184100511cc9ee90f69a207c113c089f03aa03add17be1a8e4312831383c2c063843ff03ffd3bf81dec055f217d80bf29cf402e283a1d3c505f5a080285b0431c212840944094603c322f7c131e8db7436e236ed0d8006c2036201c500dc20e26031b21894191e8a37213d08e647ff03ffd3cda0fd7473b83f781f3c1e964a6da38191c0e87044382a1b000d840d87036201b540dc006e906ef037f81b8e0da6038b01ba03d4a1dfc021d077b03b7a0abe42af213b80bec1cf402cb03d1d16b4851804ad827ad0b4004da4245048484732219c33a4891b0836a121117ee0a37059b81369123484a404ad8114013cc3d1e08008b5f42d823ffd3cdc8867021a06749101c891b0332a19a90ccc0cd6034081a440d5c04b805bb217143cee8d87038201c200b88860104bb01789187e0c57027c8f5b837101bc01c34106d45fb828dc09b2860844df853e8f328fff87ff03ffd17be1e61472b01f190f901e160ef602af90bec71b20d801bf216be8c6f47ffa79590be40be7031e02af93b6604340e8707aa820022d7d18de87fe07ff03ffd3c1a86390f0b077b0157c855e42fb017e5172c05c50f14018d9187e1e3902cca787d15d6087b020a81549101c8d2e433306658200211c91ffc0fff447382cbc121c0b0f420a811a9101c86654333033a80d0206910e62046282d821c410e2486c006c3838181c3405c4430086088200211c91ffc047c42cca33d915d60ccf020a936f820023ffd086819d24407219950ccc0d2e043d85528200231bd3bf6080e4332a33390ccc0ccf0697033d80d7805524e5d231fd088a77f20b888976131f1dec3bcf047245afa31bd0ffc0fff421a077b0157c855e4ef3817e5172c0c7f420aa2438ef1c1590156c8552469da1998697431bd1ffe8abe464b055e8239235dd1af48666066b034b80cf817c60aa504724637a1ff81ffc0a1a050d814381c9c0e8e03b903b9c0f5c0f5e03da01ed91ede07b803dd23ddc0f780474023b033183ae40760424e02b98ec341b18085806d008e10638425c814840a7c89c7451b9b9d867f83478e80414f9148e41b63970742a08008fff435621ab90cc80cd6034d019a80ab48a8f101d040043ff03ffd2b4885e6035621ab90cc80cd6034d034fc1acc066a02fc8203908680a8f0557a159055f43ffd0ce286724b5fa1998199e0a8f03500341c0ab08986454d927382fb0abe87ffa10d8268c275c162e0a160ec0875f447344964a6dc32d880dc4235168c493a20c8905e46c381c0016bc9d740b5d0b5e42d72412d09280b46211b0a4e423402b983aca89ff050703ded13ae0bdf0e118754c347413b335470fff4eaf215c83d8c2fdc0b889268182d06c21baf09d70ea383ded38461d530d1d04ecc3526103245ed8285cd51c2c1c277e13b30d49855392064858505ed83d99291a860a4301144285272747509ca1d02043b874943a601d34046d2738c1e1e9d3509df84ecc3a2694db09c684ee460b474c43d8c3ffd19d69d2d19dd15a43a530fff434d234dd0cc80ccf0803219c8928c3ffd0ab4854602c40f66820023ffd0d5886ae4332033580ce0066a24a51a230f2305f9157704004677034dc08d8883e0ab312891ab5083a08d9106e0ab513bf09d995e485afa2ebc0bac13e60800880e4332a1998e644148409720628031b21c410d8006e606eb176a858707b182b2055e84ab89e78380a6c80211086c4070d9b2f82d8237181c0c05c44300825d84e3c2d7d0ffc05f942e482e584f3c19c10ce48664066781ab01a6e733a1ffc0fff435001aa80b32157a185e319a08008a4e47ffa1398086c08964338219c50cc80666080321a20104c267e0a4204b904ff2263d1bac86c01b6f04360bf30a3609090b5f47ffa56900ab2855a454d9140834081a440d6c0c46025c04f98675a33bd0cc80669035601a702b48156a08aa061609e904724d210fff825c81484d09c1005110c041146bfa1b150d8006c606c7836dc0e0c085b333f040142d821508150c0a8702a203a580f88040a020602dec34540a17392908964b3a019c10ce4974503320333c198e482a1ffe85721eff1c8005ef872250c708ae60e362193019360c6e45af2484c389418e11ffe855c057304ba438d88c8f45fd24cf438a42f7ce3c43ffd10ce0434021a85ef02d7e15502f8106384e35071b415cc12e9266708e6431c21b440e28048442928c8f85fb82b982766305a11cc86384443070d8389888fa05730412d1b0e06c806dd038780e24085b0637218d9195e1c5645fb84b9860b418e1191e87144360037f816bc8b36389d08bf08d50c3e44ad84ca8473243cd0c7088860368a369d0da886c0036201b181b1e06c906db81b801bbc0e1706df838bc10b6053e465b05518e0bc2399146c0a37028c07095169e05a0024221b450d8006cc06fb01c380e2008ba063722bec61f42399216443ce0a6c0538053b024dc38268e56074b01ec00f881a2a05ef82b98d9346e010c10899a426f04c98239216c118de8fff42ae06ee1163e059002c881648164c0e5f074f81de40f6a07c207df83f1c304c86d146d32369d0d800d870362037981c2e06fa0382037ac156e0fea4deca2c6816ae05a805ab01f410ae80faf47f7a3fb90ae407f642a303fec1fd68ffa03fe03fdc1fec07fa03fc81fe00fe88a9745ed8174460b43ffd37a60f164de6215c00ae46972379e8bd70d93216a4dbcc16c10b888bdb37650a4e45afa16c11ffe84e6021b022590ce086714332019980d5806a0055fa17d817de0b7642ea0171117b66eae15cc6d9a08028fff42ae015f92a222bea0b60982646d32361c0e0805c445fb1baa8c13218e10da286d4436001b181c2e071007178182118dc8636465701860647c3018647c1005110c0d8f03700216d082c4e560ccc0435059781a802b0c1b280dc26e02080284ba0d8a84e08200211b111b48aaf42301a0987ffa16140a8c2abe1ffe854502a302be83ec41084467c10051ffe855c044301365135e841910df05b04368a1b490da886c0036101b181c2e0710071b038bc0c6c9b6b02ef0608831c2303817ee0c8f43120cb787ffa6a450ae40b16362905b0444301b201b740712042d813250bc018da3642293a0b6086384d9f06d202e26060a460b2171117ee0e06438221b001b0e0710038b018d9195c323e0b608e17438621b000d840e06037081711135c85d209b306384d97a385d0e188e1a436001b081b0e0714037081c4809b2863645fb81890647c16c10c70860a460b22ffc0bbc0bf7031b269dc647c60990da286c0070b81c40d29c1414d8cc16c10e00870146c381b100e240e1b352b0fff421b04dfd2ce85d16084013260ac41aa20b7406c2917ae1a8a352704014473210c410cc15ba17be04014473229390b60863847ffa1570356c851103930393c1d1e0f5f03dc83218357c060a460b2301c0bec0792427286b3d0d800db7037001c280e200c6e431b217400b888bfa4703a1c110e0c86c206c381b181b6c0dee06fd037a80d8a0ab7059f018a00b589a6a457b06b4c082284be09b904c98200a2a9c0b00884715b705b047ffa38180b88971303c4210d8112c86704338a19900ccc0d3a035002ad8157e8596356f0fff42ae01c3134ea06c2037f01670167c16b20b60863847ffa157035468e1743862386934ea06c003610361c1c0c0714037f01c480b888c6e430c13a18d43063882d8237f90e00870143600361c0d880e0603890386c352605c445ed831b90ba0305a17ae06000c15199803e89a6c89d18c8f831b21c410d8006fc0b050e1a46c381c48189c18da182c9a8049c6a19301c0c9a7618dd05b0431c21829182c860209d4a1740191e8c6e438a21b00388416c11c2e8e1a43600361c1c0c071202e22186863741cb00f64698e1ffe855c06fd837f8d2ec1be40df805740b01074c34b9060a460b217400bbc1712286213da0b3816b2304c86d146d321b001b0e0e17038801c10297a06384305231b90c6c8cae290306c20dd506d146d321b510d800d8703630385c0e080e2f0305268fc60b42259086a5f1a165e52be0b6086384603018042712323e149c99f442729a2d823923ffd0868087b023e22cbc08ac12220a3014fa0b44044115bd1a284d148689d162c3e7a162c3f9e0ffc663a162c0fce03df039dcc9e410e8c9d421ecd04412b80972263e16be8c6f43ff03ffd0abc8abe4597017c8172c17e6101c98df0c7685e8828c0256c0a7c8dde437821b001b0e0e0606dd0536c4c7c209c4074100108e499fb0407210a408a808da4675a19d90cc80666033c833ecccac11c9198e8cce43320333c19f40cf6332b199233310400452722d7d0ffc0fff459782298338894af046d219900cec8cc7069d01998101c98df0336033ec0d400d4e06b381524316a841542b0215e9145c05cc0bf306714c4ca199819f662d60800847247ffa10d0086a4052191e8bf709b30db746dd21b001b0e0e06038a03868a884293919d60cfa046d2295cc5ac11c9149c8b5f43ff03ffd110e087a023e22cbc316a8abf42af21454145c05ca0bf3040142d82301c0c148e17470d21b001b0e0d7f0703036e8099284ca44bb012e80b8884b1082305b04264a132912ec095e0b890411425704ca858b0fae820024dd8239462d423e448d84c7c1ff83ea41ff81ffe85720cc682c583f94662d162c3dee149c8fff4c75863a90930196f42a318f38473216c10c708fff42ae0385d0e1886c0036101b440de80e06038a01b84156e05c4456f22fd80b4405a10c7393958cb6a2c583c2c65a832d28b161cef0b161f9d1967458b0fde8200211c916be994d42260226811360eaf075b2235916340ceb433b233bd1d3486640333019a40d580d4e034e015e50ab48aaf45c702eb85bb43ffd32208435021b19448793a1e9909725c0a17ee4ea6292011f231e68b1603df03f9c1f3c07904c918554008740f3747ffa1570167c0c070c9502b79156e86f446f5237ad0d800d8703620385c0e080e2e2a2106f646f721b000d840e17070381c54a88429390ce498994667827fc0a020a07069b83d6d1e8e855a44ad82f1827240f374603812e40c14923721d9040045afa3ffd112c96740338219c50ce4866403330333c198e0d3a033601a801a6e055a4557a2eb831e20b7642e301720157c8ab642a702039082a8454058b016207ddc2c587f34203931be0b76421a0171855f4215c162c3b5e08e4966b149d0484428e0c8f85f7812b04cfc10050b6084a10251098e85afa52b0637c16c10c7085c102e1017d017d40beb0323032381cce0735075381d540efc07b807c781f800b780b7e0321041fd21100e1743862386d0d8006c20362035fc0da20dc6037081bf80de21826096322c1c30ac18b14c18185287ffa10d4165e08a609110a4e4c370622514ce18470c4602c5c0ed0849802c403ed9313e88e647ffa157011f4049402ce0b5b847323ffd090884850c4c8609c44b4100108e48670433921990199e0cc7033c833b808f8846c446d222f8c45461493108293a08a8203a149c853e4c4122c5c0ed08a0e058b0fdf8c2922399149c849802c403ed930ea04844242814640f4284550c1788da847323ffd0ab808fa02ce016885adc229846d4293909ca04e603cc23c6d30ce058830bf0401453381365135e84190208a12e80874138a11cc8fff42ae014f9138c8a36024221670124e2d6e13fe05340c1906144162e1da2149c84980c268283c7ab423993072048442428610c167c2d6e1ffe8867021b0136478dc100108e48b3607db260bc08d888da445f8118008a8405211cc8fff42ae023e80b400b5b42c4059c850b01da110ae3e9e08e48ceb4332019e408f8843a043d027183cc415c87d3c5f7c47341001149c8b5f4ba285f010a0c0a06028285fd82f9060321d74849c24610400452722d7d1ffc0562057301f492e8a17c04283028180a0a17f604072331d0cca86640333033f81a0c069a06a7834b82ff697ff42d8855285afa2dd912b40bb709830ffe07ffa15610ab28546161f0472443b04bac08f886794332033f80d345f3e17ec0bf702e22323d0c5432de11cc85180beda1c410e2486c006c381b440de0053e424d171486c386f082e2218044e3c18e10c6c8c6e43130313cbeac31b9281c4ff208e48cce4667833d8be34301865bc10011ffe841e041d8156109828a8e12b504724be2821ec23e4100119ec8ccf0667010f040745ed108e4843c043d903d8200211c91ab686ae46678335819ec066a26e9040042392293916be8ffe07ffa5d142d08892e021d0247810ec091f024702039198e86654667219900ccc0ccf0675833f81a0c0d27034d0353c1a5c0d7e035e01309130c96c20b480259809480b7644ad21750176e04b502ec82ed813bc12a042ac215650cb8054502a302c1c161e846a422805c382ed28ffe057305b440ea40f6e079723f5d0f5296de4314014200a420dc7437221b081b0e0dce03760276c4fdc5b442e041765083f974482d8218e11c2e870c470da1b000d8406c406e3038180dc20df7038085b792dc816e80ba685d410be80beb026c0f1b82d8217112e964ece11cc96eb0c71040144732227c1d6e8e9b430d0afe88dc0b5f8200211c9149c8b5f47ff03ffd2d08892e021d0247810ec091f024702039198e86654667219900ccc0ccf0675833f81a0c0d27034d0353c1a5c0d7e035e01309130c969004b3012902d840b7642ea02edc096a055842aca15140a8c0b070587a11a908a0170e2e23093709090bf605ed8c168b4a85b442e045bea0b608638430703078183e0f5a47f3a3ee915fc850806fba50c031ac10050b608a86054383c9d0f4c8c07029092a58473218e12d62908807032381d0d8006c203700371c1bf416de4b7205ba02dc08a1e0288826b83c4423990c708b2702ca05ac8200a2399086412041c8d16d9075b93bf87ff03cb90f528c07029089c78200a2399277e889e044f81d15167c06280b03040142d822518128e078643b721dc5180e04e24314014200a4206e444fda361c37642d7d1ffe85b12d0d040047ffa19c10ce4935443320333c151c0cc70683834dc0ab0880e441f84c28200211c916be85b047ffa247810ec091f04072331d0cca8cce433201998199e0cfe06830349c0d340d2e06bf01af0098489864b4805a540b8885d42d0f15e30304a3059180e0bdb1e6f0b5f4a6805a250b6205d905db04a804ad42d7d1ffe8b764547015482ac4100108e48b5f47ffa4bac08f884c2433ca4a490cc8083f025b01a68928415182ad42d7d237059a608e48a4e43562356d0cc80ccf0338033d8112c892e0497847c852725995125c092f2cb908964338219c50cc80666069d01ab00d400ab62cad0400423924bac08f884c2441d929285afa225926fe06704338a19c90cc8066606678331c1a740cff06b38341c130c9097093da4d800b62256a0800961f4214010a8101c8cc7466721990199e0d3f034f02ad8110e14db04eb962685afa31bd1ffe94d00a8f01579157e8a8e055702dd90c648c6643100192863fc3ffd0c148c164301018000bec13ac294d0fff4b05a275c29b6060a460b24e340c040600060384ea5294c879a45fb0165828840f1e43ee210d80a8c4c9e149c8fff4af9257090b2c15f84497810d4112c86704338a19900ccc0d3a035002ad8157e85f604eb95a587ffa4e48264e8a8f26d90bd705ed85c482d8257b47ffc16c11ffe95a104eb856950bec15c10aef210d82bc605c443000536c305416c10b9c0bf603052301c787411c9149c8fff4ae8219900ce00d3f044b224b808f88cf74334834f8156c571208e48a4e47ffa19e41a74047c455b024b8112c8671433301a80157e85960a8a0b5e852722d7d0b608c6f47ffa24bc086a08964338219c50cc80666069d01ab01aec06a0055b02afd157c859602cc02a3818fe8b76432801750294c85ce0b8914db182d0b5f45e3817985bb4275cac0429992a3c0a3f09ed0abf823924d0116be8c6f47ff03ffd0cf28cf6467ba1990199e0669034d034fc0d520d5b069f02ad826d88a8f0993a2af9192c059945f78161016ec8bc70ab504724527231bd1ffc0fff4ab1a24b8125e047c433ca33dd0cc80669034d034fc0d520d3e055b0111026d88a8f0993a2af9192c059942fb01610182c8bc60ab5040047ffa554d086a08964338233990cc806690663835d80d2814d00a8f04c9d151e4b7608e495504a09067087ffa49449b6455150a7414db09c6818290c0413a9496d92c685fb8c8f8a9f153c831c22d790b5c94a9064d01688987c275c29b6511e149c877603d881f541d2e14be07d7254b9141c0ec744eb8536c2a20934220c905b04a8b2213813ae14db0a8824e34182c860a438a24ea50ba406c006db84ca847321190242411c9149c8c6f47ffa1660121e0c7f451f8a668a86a52a51bfc86c0038a1510841b054c831c2275c29b64e7611cc8a4e42d8218e11f3e89d70a6d84e34182c860a49d4a17480c040600060382fd825b614a64647a1e290b5c8714438aa16880d8006c2083984c3d0dd20dde06ed83b1d09180916029f227b80a4c879e44f78185829808a26022a833ad0cec8664033301a301a3c09da09e905b042f7017b02e242d7d18de8c66431921850184c0b7643100c7f852724f1c637c16c109d20c070304a1829270e85ce05dd05c4852723ffd086a0a270597822b82444293909304e5e29788bdb2497148d463721c450e2486c206c381c000b5c85a102d102399262218e225d833ae149c85150453142a85f38ab683330676865b8c8f85af216b90b42510a11cc85b0431c24e340b888c8f496d838bd16bc86c6024d024dc0da8121208008cce06ad82039280a481a1ffe8896443d010d89334491c33cc17685bb4428033b418e128e614664a3ca520424608b5e429d037f9182c86c0032613988473218e10a78049a049b830590908864c25e908e64a31a1c011b0e0712050b8c6e8301016840c1485ac429d027581bfe870043610361c1c2c07120a020c6e84732514828b80b5e453b01268126e0c6e4242241e8388418e11bfc870043600361c0e2807120647a31b90a744e360b6086384a23a14f016bc8dfe436001c50191e864c030c12fb82d821829182c938d02e813a982cd018e125f28c8f424d01688999423990c708a1e028803ce90f7c8f674285030dc09ec8c6e437521b08388c14200a141e720d8437de090885a2092b08da4244219d90ccc33ee08008472452723ffd0a2a04d24687a1a250d148664066783358198e0d3a066d03518156c0560443b824389d5c19900cf24d02198e0877203305b0438a21c590d800d87038801c1018dc8c360b89109916bf05b0431c23ffd0ab8064003010303d0ba02fea0c32323e0ffc0cc6033107f287ff01f491d8e8b1e1f5d07fe057307d483890c6e820022d7d18de8fff444b219c10ce28672433201998199e0cc7035601a201a0e0877040721294098084b404db813410be44f4a0bf031fe0aec2a5a16be8fff425a025fc16ec8bef09a50bef16ed063847ffa157019362fea11cc8fff42ae02218122e21be0d80371a19744bc611cc8a76024d024dc21d88484483d0db789dc08e682d8218e10c0a0604274b0bf705fb13a98382249651b0e049a049b92ee84732385d25cc86c0024d024dc0da212120b2c2afe082a203a167c2b6a0b608638430101800191e85c4438b2361c3824323d0b3805a10b590664250f060a49c681808647c1b0017ee0714191f0586022a88da84af04da8902889682e305f987ffa10d0086a4db20ffc09d71d5d05b04305230590c0005fa0b890cef08d90fff42ae016b91bfc86c0037a01bd8156e2b6a1ffe8436044b219c9199e0d0704c321298094a4d52198e06790407221d823e41005105e0416135d0cce101d067643330d4e8200211c910f408772029063847ffa15700de806f6038a02adc26882b6a08008c6f43ff03ffd0868041402540129493f4173826d417382fe41c011b0e367a16be8670494d82dd90cc81ab2198e06790831221d8807c18e11c0c870443600361c1bfc0716266905a1191f066419d70d870e2d0cf6043d047c85272141426041b0038541c102e2418e11c2e8e1b436001b100e280701086f8c8f8647a16b920f21c52080084014239223990822848442090121480a4404823e411c9149c8fff498c821e8112c892f023e219e519ee86640334834fc1a7c4b721ffe86704338a19900ccc0d3a035012dc843d12eb836901c5480dc23991ffe855c024221b450d800dfb06ff016705af437f85af423991afe8d8643600361c1b360dfe06d3011c5202a2d7a0b888600181f08e6431c22cd80b3404844647a1b510d8c38be197631fe116e10461bfc4b1a1b4c12120cc835ba0cc81a421a0c9248255305a1030104b0c56d423990c708e17470da1b000d8806d1038a01c0480fc21dc40742ad82af418e11bfc8701436001b100e280e1b0647a17e860b43ffd0ab805a20220816b91bfc86c0037a01bd8156e2b7a1b0e0700059f05ae8208a1160242418e10dec92b31bdd04004239229391ffe8402021a02259125c092f043f211f119bc86660cf506c00361037f81c2e071505af216b90c1285a1064d8c8f82392293908f8892f250d09c742b721b950d8c1be21b0e386a149c8c6f4533219580a2831fe08008670433921990199e0cc7068382039096c130a251219ea08008fff421a01050112c855e4338a19983504199819bc21fa0ce0225a08e48fff46832341d0cc80ccf033c819c892242af90abc8c960bf30b5f47ffa2dd9156c0b9605cd0abe83600dd6836106e1820022d7d18de8fff421a012a008280b7642f902f9c55f4427c7034385d0d80381a09d209d61e1d063847ffa1570197c06600647a1c510d8006e00385017f026d418e10e08903f46c3832f80cc00716191f080e421a089685bb22a382ac423991b4c1242090905b045eb83dfc2e24199033cc199034d419900d341566112c843508f908e6437801c000a7c848c16bd05b042f6017b80b888f7f442b8ec6870d2361c6dd418e11936118e48508c1684d384cc8200a16c10ffc0ffe0208012840944094604a3838fc0e42073e073f83b9c0ee80ef6077b83be91dfc0eff03c0a3c1c0f080409040b816f816fe11f10904121286c3870084eb848250c7091fa436001c5084e412a05bb43018270c341c84bc47e02d74275c23f0480e094a261a213a33ba180e138a16bc8b370473247e00b5c85a2024221b450d800d8f06db91f483802361c0d900dba04430216c4c7411502ccc29390c708fff42ae022181ddc857208a9a19000c9011c7424281470166e0b5e46ffa1c010d840d87036501b580dc20dba085403b69087004e6021b0246908b4077842a30275c08e48a4e487622f18131c8bdf042701e190b0843f611cc863848db0275c237605ae45af2168819360484483d8c1683600e1783802361c1b7443b20bca0bcf16ed08e645e304621235e86c00368816882424293918de863847ffa1b301b3606e906ff02d79193c0c9a02cd013d80ef08edf445d8151808e2884e05ef81e190a080584030b015690d34869c4332019a41aec06b9063fa32e8633418e10de207010851053e837921b18381423991ffe855c02d7237f91bfe87004380a1c090d8006c206c381b100d8c06d106d7037580de806f6037c81bf01c3e071806cf0386c0de40484455b8275c22ba8a670249024980a4408de45ef818b015bc860602c0a15d115ee057c193f0638429f219380c12846404fd0125517be062c02b60b068473243c9178c111f48a182cfc0b5c8dfe436001b441b5c048442928119008741256156c2afe11cc88fa04eb913f85470b76831c23ffd0ab808860890237f91bfe8701438121b000d8406c403630365c0de806f6070b0386c0de40ab7059f844940a7c865a02920110856f43ffd0ab80a3605fd01808304c2cfc2d7411c911cc8a4e431c23ffd191e87144717a1b000d8c0d9b0370037f80da805ae45af243d1090a0b36048b0245c091807784238a1518109c09d705ef826b80f0c8eda42c201398086c055a434d234dd0cc80ccf033c819c808f8892e112d08e642d00484831c243ac191e87144360036dc13ae263e21bc90df4380a1c090d8806c6070d81bc813ae06384305242fc865416842d74239921ae05ae45a304359090889d6216509d7219308e6431c23ffd0ab80b46032c812110da286c003850385c17f4303e0cb414fa0c708dfe4380a1b000d880714070d8323d0c04182a08c8125611cc8fff42ae01230146c0b5e46ffa1c050d8406c4070b0386c17f4305a0c7086d1436a21b000d8c0dfe070b838bc0b5c90400c1509d6213d0638464f0193816bc9008182d0c9e16bd06c41c3706661a3d06c01bbd0bf7135f0ccf0ce50b3f191f048446c38da682f202f385bb426190984840045afa2538129e080e425b0b7686538c5f84cd09ae831c21bc00e2c053e464f0c8f82d8237f90e0286c00362038181c36107f0b89094f16ed05b0431c217d017d418261c2e86c00da306c01bfd08e6431c22878143e14fa180e3cda0fa20fa703eb01ec81efe417a199e34de11cc863846d301bc00e2c04844647a28d80a4814fa08028d8620af040043ff01e000f94203a20b6904b46c38d868200a275c20968d8706cf036e820a4842c042d04118200a11c508e090104264a10680848104611cc863846d301c001c3407160242216b916bc860a459b81964647c2399205418e208f88400433ca33d90cc80ccf068303338130c84c2424f080e8473216c10c708a1a03da01ee00f7805c4470324090382423990c708d7f46c321b001b0e0dfe06d301c580b5c8b5e42d081688191e8b370909040047ff01df00f8a203a122c121208f8880e467b2333c66742858265411c90ffc07ba03f1047c86630182916bc8e1b436207018200211c9198e0679040721eb80f8411f2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17957 22052 == neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17957 22052 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 10 0 (by decide))⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107)) (b7 : f 7 = true) (b8 : f 8 = true) (b43 : f 43 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [15, 17, 86, 169, 193, 200, 207, 215] := by
    by_contra hno
    have : (neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 15/2=7 by decide, show 15%2=1 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b43 b84 b96 b100 b103 b107
