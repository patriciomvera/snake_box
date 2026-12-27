import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348867587))) (.fork (.fork (leaf 4496351235) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 118482109776551452888604806) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370723245044590043146)) (.fork (leaf 87420906365063) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198828687) (.fork (leaf 120295719893919480815894662) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114910844559503) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801122309)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550660251) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 1351717) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 55528894341157)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540137479)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 127005875364007) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727649128485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 1400875) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362477601)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 46734412128261) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127008023060679)) (.fork (leaf 127008023109831) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 57729259970569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132458688581)))) (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59929625468997)))))) (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327135158341)))) (.fork (.fork (leaf 46734814781461) (leaf 64327135158293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134705007206597) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 122610110882003) (.fork (leaf 122610110881991) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804116164759)) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 103972048137830297584173080) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579551) (leaf 123710025212113)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 7181475939)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 108807751488355205487820840)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311194236051052899713198) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 132507057660081) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310192311) (leaf 136905775554745)) (.fork (leaf 136905775456473) (.fork (leaf 136905775456441) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 8389615723)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (.fork (leaf 16980599019) (leaf 17114816755)) (.fork (leaf 16846315755) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607285) (leaf 68727732084845)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))) (.fork (.fork (leaf 70927023825007) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4325721) (leaf 4227421))) (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4432411)))) (.fork (.fork (leaf 4465183) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4538783) (leaf 4424101)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4555175) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4440499)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4522423)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055)))) (.fork (.fork (leaf 4538823) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4424165))) (.fork (.fork (leaf 4440549) (leaf 4473317)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))) (.fork (.fork (leaf 4555263) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1335307) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1597451)) (.fork (leaf 13825564750) (leaf 1794059))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 1990667)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10201751576) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 12080021523)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 12550602776) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (leaf 15771828248))) (.fork (.fork (leaf 131951596797976) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 1990691) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 13087637548) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 16308863020)))) (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13423304776)) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13423370312) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff9311d0a860544085b2b115979484be1f068c2e50ffc4c4742a181510216cac4565e5212f87c1a49d6427f4c0d232db198498428a1702a081508979485a9261e1306e310c3ff8981604be028b130bc1fde0744076f03c980f8c07d603f6116943c141ff846dc4c2a64eb12e683c243ffc98160e9603a683a980ea8075d039e916943a643ff81ffe4c1a03ad32f340b612f42852b2f56981a4c142310b2f3493ac4bd697a14c0b26069303c097c4bcd98130ffe24ed8edf87ff12f50793c3ff897061fe28a984bca42d4810b097c44be5453323ff8979e49d607f781d101dbc0f2603e301f580fd81b5803c131695143c050d03da23ddd87581a02452f0377d1b4e214806ff8329c08dc0545432ca13e0284c1ff81ffc05b01fdd07fe07ff12f741fdc85b897a10ffe25e7927581f1c07ed22a602d9e4e9500340b70ff620ffc0fff0797b27583a7433fe5e543ff897323eba09300ffe07ffbe0683ff03ff8977807f607f721fe01dbe0f2707c703eb80fda2c452310a28ba4e941ff893a849db25c192e64972a8a1702a01196d8cc2236e25d7327580fe52eaa1ffe49eb03a62940614ac1ff893ac1aa843fe03a3c1dce0f2e079783e581f2e0fb603fc92e680f088516258807a38517400d83ff03ffc1f6ec9d60eab07fe07ff92e380e9c0ea703ac83ade5be41ff893ac0f2f07cb81fc80ff44b84442b81e110859003696652dfe0ffc0fff03feb27583af41ff81ffe4b7b24e9075c83ff127580ff80e8f077383cb81f2c0fb603f881fe40f08c00d425f013b08cb685810d54211f496ae20bd053321ff840fa20b4452f014c80f7a866942868831d8b4a873245ab81b540fd4871d93af07fe200730ec5183c0c270d50838fd0e408721439122d5c1b4e06d4036a81b580fd48dbe06ef81bf80e040704038c838dc0df2072a039d01bd00e6c06fd04c72174036d805d45077017100cd2853291af07fe24f5b27580ff807fd074783b9c1e5c0f2f07cb03ed81f6e07f103fc811f43b4a9aa85072829990ffc07140717038fc95ccc00e11b932c410a1807bd446b12a880b100ca702e805a6855b92b4d181c2c25467f836391b1e86c9451781a100d0c06890346034b80d101881042b811e10ffc4aa125732120c7c84047c465b232dd61b00652032801ef575b607b66576227581eac893f7d6f07fe232da8de97d5a4a721f5b8f56846b817403fb808ee6397837191b8e86e443732369c0da806d506d70373c0e34071d0733883888d9015160ffc4aa603db2145019fe4aa2042b92b28117ec2220bb0856a06e32371d0dc886e646d381b500daa0dae06fb01c501c5c0e3f039a037f80e34071d07338162008fa08d702e8127808f5885a642ea218100ca00ca702e422f3975b604f1242ca17c04fbc13c819fe0a2f2549a215c2bf88dc6437331ce011ae05d00ed2a369c1b5c12b042c08399c089420fd692f07fe03f5215309476465b51bd2160494ea07bd4200a11b0194e08570477237190dcc8da706d7037d81bfe0709038a038b81cce04f002c40c36169b28b4e42129167a526897dd10ae08d70477237191b8e86e446d381b500daa0de6038a038b81c7e073406f701c680e0c071d02c4129680a8a852502931004c20a617520bb08a7702e8014c83e9e853002ea216950cd284ce05ff8337c25222f3a14cc84e8049f929113102842a0340a1a081a7e9db20800b23912cea8a9893f6095f0407221b8116e492a08008a6643ff013980a7a09d6027483d590f60893f028e8c8e494148463250fa11b00f7a895f0261234fd0d408682034201a041a2c18811f0f927ec40741ff893ba49dc45332257c0a5204c2469fa1a810d04068403560355c0a0a8c9619108215c0cb488ef4320011504f74100193f0895f0261234fd0d408682034201a041a2c18811f0f8203993f649dd2c01057e11bd215542b141ff80f7ac9ef46e32369c1bec0dff02780329c284c23b908ec8426022a307083ff03ffc0e9c0ea703aa81d641d6e075c43af01a00145f274a80260524082905d4991006e4823607bd83ff03ffc0ee8c9d61d2f05c40ba904ee02c3465b96200aa2a32dd23a5921e493a64e62b100551516c21ffe49734273014f414fc10b64277013a813ae04ed074b01d341d4c075403ac03ad80eba073d03a823a7d86d0074c64d5219180b880cb74398a1cc90da806d5039c01c7472fa8638175d49950334a17488e900a6647ff837181c6e073002ea2be88196c8cb742ca81d45192c06510287024fc0ea4852990df0a6645d7a17611ffe0734439b2369c0daa0dc6039801c842dfeafa2065ba32582c0a875146478109810bc050e049f81474179c875642fb032980ea485291856921bd584a05de4310b0b887ff9196d0afc415702c308db846f4858002c183a580e9a0ea603aa01d740e7a075664a01251092b847ff42990125092851dba14ee49485a4bb250d0e60873145d38369c0da8476e439c8e3810e06072403280323c19ec86351052815442fac8dc9852a3fd863c248b082e28e48da4bc369c0e60d25e0cc40646065ba1cc11b4e05d08edd05d847ff03ffc0eb4ac4517e8216088c42842c20ae082f4922e86620323032dd0e60873247332369c0daa06d6037001c180e5a06f20264a1329923286700d28831d9112e860320d704014d3105458334ad25d1ccc86d60379013290a6404aa34710616084aa18400c2a0e3f4390a369c0daa0e37039b1240c588b188691fa464045d7214f40b8817670cd30fff02bf1055c90484295031c88dc90b0c236e11bd216007fb0bfd0474b01d341d4c075403ae81cf48f091caa8fc6482f64569196d91aa8616084aa18400c6c4621439021c850da806d5039d01cd891ae85d03ebb06695c729a4387ff03ffc9194075a6310a1608086047ff4f71023bd121efe260b0047ff646223378196e85d03ebf48b6432811ce80cd2873446d381c641c6e0730236421228121e05d442d1047682b505bfd196c86d51c91a38d9603522b88e548dca085d05761ffe10b656200b11509dc04ea04eb83a580e9a0754075b01d740e7a0750474fb20c09134858005cf258287ff9210118dc058303ab32238911e86620328032d92e42e49690d019a614cc8fff039a21cd92cce8da7036a837180e6016ff465bac360192c0640032401d490ea285290286024fc90de84541686235591aae8682034201a040d8c06a00c40af528477a11d9084c04630207119c9214eb2a60802c85846d381b741b9e0e3f242ca399d1b5c06e602e80235c092a88ee441f888e900185d8853323ffc1b8c0e370398032d9196eb0d803290190075b6066e03a921d450ba8850c049f8168811dc84764213011508ce491ce5a19258245cf8176173f8b21d03290ec846442321805e7232dd4ace0645031d219a56e60319e0c72c8661ffe482a4277013b486d01d328cb6c8242411218588c42c2957fb10ffe15450745853323ffc8ffca36e02c30160c0b000e9603a683a980ea8075d039e81d591d5e874c61b422d5c097c4590450f014340ea2875263c391ffd0a4605240334a19442dfe8cb6436a838d88026e48e8d091b0614cc8ffe07ff83fbc0e880ede079301f180fac07ec03ad318858a7e87e843c1212f816ae4590450f014340f688f7761d6032d9196e865106533adb853323ff81ffe0a77029e9196d8f7e0fef03a201d141dbc0f2603e301f580fd8075a6310b14fd36b007e8425f010b0417a1ee20b6981e0916ae4590450f014340f688f77452f90eb00cd28c8e196f040147ff88db85514058602c1816001d2c074d075301d500eba073d03ab23abd8f40c7a9429902099fa541c501c5c05880b4b0a6647ff81d3186d08b57025f116410a1a0a5e0ea50a6647ff91d9c0e98c36845ab812f80c2c4590450f014340ea28752452f91e1c0cd28c8e065ba1cc10e628da7036a037d81bfc04a95cd5073446d381cc186c429991ffe058923afa14300a1c075243a8a11840c923c911e0c91dc914ee0a5f027e31ce8141c11da0a8a852423b20235823b438fc0e6810950334a17100c8c3b150ba90532024891ce823b437198e748da7071f8fda1c7043ff81ffe059a02d621b050d848682068781a040d8c06a20c408b0943c96075063a00235c0ba005302398a17511b8c85c406d3817611c7e38e0484a82ef811ae1ed28e630e37438ea369c0daa0e3f03993e0586e325f75fc7437190dc88da7036a81cd00e3a05d0877b08ee584e04768200a1c190daa06e4046bc6e482d8829991ffe0a2f2377a3038212a8636071fa1c810e428da7036a01b540e0806ed037c81ce80e6c46f9453b8966d084c14cf12e1a1ac50d688682034481b180d4647054286014380ea487514e31445d8200a3ffc4c8c9e4b029301d410cd29c6212a7a10800920129909cb0a6647ff815157f068a5e0298010980ea4875042862538a3500fe3808fa040147ff91ad08d8a8a77237181d4911ac254d11dd0a6647ff91b3d0e60873246d381b540e680669429207d750a4c07514f61a97dd084c04e8049f8974d7d6eb096196e8cde0334a1cd11b4e0719071b81740692e40130ba904015fa531b05092295360a8a977b438221c191c1c8da7036a81b581c7e0729039a01cc80e5cfcde14cc8fff0286014380ea48751446b0297808ecc6a402a2a5ded0e0c8ca6036a8eb6d1e5c149013de04fa1858bf358331014c88d0886500200a5bfd196c86d5039821cc51c6c071d039b039d81b4e06d40392011f4393eb8e04829881510c6a05d46009a209c08280c8f0beb0545438221c150e0c8e0e46d381b500daa06d6071f81ca40e680728039901cb88cde0cb752b396f285332273c12be13060bb085454bbda1c191c1c86d5036b01cc80e5c0cb75f85019a5193e118b2de507fe07ff03ffc0ff487f642c30eb782ec21ff81ffc0fff232022f18178e05e40667819a00e8c0771077301e500f9007d807ef01fe90fec8eb7424d119080f44be0d097887839564108a83c1c3ff81ffe3e072308918858c28462a231aa3c580f8040241e6d0fff2318118b50ed046270eab0fff03b09189c3a750090802c8ec68c4f079203ea9009079fc10058c4484090200a1028978d186a310508e630bd18508c30bfd843400f8340f3917621e1cbe0d1ddf07fe8c2b0ffe0793c5dc8797c5db82ec217940bcd00960802840a03ff03ffc8bd645f162fe03a580e9a074e075301d500eb00eb603ae21d780e7a40b247ff81458822a1d320bb087fe22f9218f818fc0bbf033181ff5145c0616811d45d880b30ffe03fc03c9c1f1c07ed0dac2fd087ff03ffc0a841011609881cd10e6c8da7036a836f81bbe0721067f83c9c824a1d6a7f661e820ffc07fd07dbc012a2e9214600f1407c41557900903cd517311e2e0f7f07d38aabc80483cde8b8c8ebf03b301db4555e40240ec5270b22e021d000e862aaf20120e7fa2dc900900f420786079f09660822aff62097c45b543c481e41557d03e8555e87c5095d9054c3be410050ffc0fff040b012040904073e474701d217c081dca58ed425c0200a1ff81ffc0fff22cb11641081a0edf43ba23a5d0d000586167d110243b4c1ff81ffc0fff039f21d1584541d220b34040142ec21ff81ffc0fff22bea15200a920fae47dba1d550b0c049a0340115fc86e43e7a16be0c2e764f07fe07ff03ffc8aec8f274797b08a83a741ff81ffe0a2e229c115308a7ec55b22b5115910fe4875962b287dd83ff03ffc1f2e8ea743e0a6aa167d43ffc8abec552075b115703ab41ff80ff20fbf45b7c55883ff01858185e3efe1ffe454962a8315480eac85835989049a0d542aaf83ff03ffc0eb8842d1f7f07fe07ff033fa090c1ff81ffe453f62a101d710eac8583596d049a0d540bf5601b41ff81ffc0fff07f721d690fbc85855f730baf42ec21ff81ffc0fff055b910240fea0fee47c701fb40eb49b58211c233f85fa08afe226310eb408580f776288a213c8a18854d02a602afc0fd09a4f1a4ba17790e608e6642fb0369c0dac0e3f0379068805e743ff8838c07e860ae10e783da4100508f08a6642ec23ff8265c86814341a1a151a1c8688434101a100d0c0d0f034481a480d320d56036701ab41a5c06aa03648aaf8899007e85a4bb05700e6087314399239990f688da7036a01b540dac0e3f038b01cb40de404ca4264a24f8821488df0232811f10a3c09ee432011341179e0bce420c020bc129e06030f95059985d7a17610bbc864442fb0c200179c84a84bef047860c28a66823c22999175e8ffe2230b127416bc07e842a610719265c884f0340a1a0d0d0a8d0e434101a100d0c0d0f0349034f80d5a0d9f069701aa8557c4178422c822b811be09de023e2c1f90a54050145fb812d90c9c887f02e6345b820022ebd154e046822469017d58d4302e191d215340a9c054c222e01779101c864d3d93047845d7a1971265c8429042781a050d068685468721a210d04068403430343c0d120d1f034901ac41adc0d37069f01ab40d800d2e036881aa80d7a06c9155f10ed008e49ec94587019340c982a9d02ef2198508b8854d02e101880090815d21ffc0f7761d602d7a22dc1490334c233e066c10011ffc07e842a6101300b340ca7032ca1900883e444320dc0bfdc888e080e42aa815850d628682034ab153823c2a960556cac4a08f904784533219710d0286834342a343960008682034201a181a1e0496034901ac40d7c0d3e035401a940da206bd0473a9c280ac28b0f023181230091a0554185d2aa1912dc05c00330a18a85532a9a20cb88ffe021304cb9428e06814342a34390d040686068781af80da206bd05878c2e9163e85c0022c819850f688ce634a107fe07ff90dc80ffa0774079783e5c1f6e07f203fc81d71801a849a0276012f882a6857e11bd228b819fe43b121d921098265c884f0340a1a0d0d0a8d0e434101a100d0c0d0f034901ac41a6e0d3e035681b001a5c06aa035e8aaf80b600478453321ff8417a43b344ff90eec87a607ea42a6418583ff0d25d82b807304399239990f6c8da7036a81b581b9e06ec038a038b81c7e071d037901325821484632008085290ba88532249707fe055390ed00fd48b0e20ae0aa703db415320ba41ffa1d7416c21d8410b201a41ff8874a07bd586c21cc11ccc8da7036b038fc0de4042c21e107fe02cd107180fd4842c20ae01ed987368681564c0685a1bf90e250d248d26434a21a080d080d0f034a81aa40d5806b806bb81b140da0069a06b38aafa12b41001558e8695434b21a080d0806b1035686bcd85e649fe0800847843632363d5790abf4034101a1808ca080e4349034b854b011f21ffe0680211503a5c0e9c0ea703aa81d641d6c075e86cd0fff1f068e9ea11a215f846f48580214aa12f84a0204ed030b10aa486b4849883430fff21a82363d0d92abc8434301a241a5c06882168c316820022ebd1ffe431f4340a1a0d0d0a8682034201a180d62068c0348834b8557c08e7423a21150865a07526197a10680aaa270a020e0158560000a9702a683abd0b6005de42fb427982cd0245c235410051ffe09ff1563906a00ea28eaf4324816d482b8bc971e0c813c4104e13f61ffe43150d79a1ac50d040695155f10b4411cec1580ea50fff217401d493d56430e155f10560473c1001175e8fff034aa1a590d040684035881ab485e6080e42a71017c0ac2c1c602aa016c01d5e85de5a4ba17a81cccc1ee036b01d450de441f182b90a6645d7a1554119c05614473a15340a6c05de45f7817e4282c1001175e8fff2168a1a550d2c8682034201ac40d18040e0407210680aaa0561454b815340a9805de4757a17d80bf205b584f3040047ff8aaf860e608e7423a23abd08c6045402da90599194e34974b7fa1cc10e628e66436a8369c0da806d6036f01ba41c7e0dfe0379049fd08028fff020d0aaa40ea28827152e2192409fa84b8028302238093049f20d248d26434a21a080d080d0f03408345c0d2a06a9035601ae01aee06c5036301b400d340d6709970aafa14a4f8351b941001175e8fff02ba82bf835e68c0e1612842d81d3ca501211d81d49843e8a9702a6815380a98055c02ef220391d5e85f602fc810680b6a42344200a17611ffe416646538d25d104c07304398a39991b4e06d4036b01c241c5c0e3f038b01bc8156c0bce552e2323c0970059943a822e9c10fc0b4f4231883e83ff03ff81ffe07fa43fb308a875bc10010ffc0ffe07ff909000ff20fee43ae30035093404be20a9a15f846f49af3610f2100108f08a6645d7a19711ffd084a1ffe423b1f06908e584543a7a097c422c84710ffe824d0cfe030b108cd46f4049882a70ffe07ff83e380fda075a57e8216087e342bf884506bce0934058682a70400423c22999175e865c47ff108700fea42120200215850aaa49fe09300400423c22999175e865c47ff1054d82ae41fb42a6815380ab805de440722fb817de04b504670b0d40a08850544ef2299c14ac052a0330a173808f885c202bb211580ada243a0800847845d7a15850aaa05540407217790bd431a64d7b04004f55907a893fc2999115e41d2453784748200a11e114cc8baf42aa823384e142bc80473a11f1104e0536034aa1a59131e86820342025780d6206ad0282a2b1d0ac28bef25270baf44578ab1d58f82a67034aa27b90d0406b102b2215850bd0531608008baf42a610130835041b80f558bfd10d2a8d2e434101a180d6206bc8361040045d7a1a490d2886820687835dc1ace0b0f02b2215850aaa05540407217790bd0aaf214cc8681580021a08092c0465034908e7823c229991ffe042609972213c0d0286834342a34390d04068403430343c0d2406b1069b834f80d5a0d2e03550aaf882c8854c20b301d4982e805b020bc2237c08b208ae04ef011f160fc852a064b01405196c895e08480e66823c211c94698846521ff0478453322ebd23828468023921164115c09de023e2c1f9172c052a05f7c05e82d81058586c43ffc1d5e85b582bb073047332369c0dac836a08fa7cfe5f448e66436b01bc8d014afb423c43ff81ffe07f542c30eb683ff03ff81ffe4142430c81e540f9207d907ef81fe51fec07f5475b213b80d002aaf1f0687a183ff03ff88240854202a2040450e68873646d381b541b7c0ddf0390904c4825a8fae43400fb783ff03ff80ffa86800ff10ffe07ff9048d0d000f2703ad304947c1a1e8208581a8321cd07fe07ff033fc7f741ff81ffc0fff208a81ff41f6e07fa07f721d71801a84ec80b30ffe20830f8341e7e0f3603d101e70216c07a043d203c3a084c245d19649e640b604027256904ed207d10409199d03c21ffe40f0478b01f000f940ea745170b0e096d43ff81ffe079203ea81fb50fe007f403aca6ab5145cb05e08028fff207322058102e073e474701d2858ec8a2e3b9505d847ff03ffc817840d7431f031f80ccc0bbf033181fe10ebc8fd74517016d6011417611ffe40cf45e3817901d6e8a2e030b405c830b028ba0664af3561ac3ff881908fae605f07d28200a10201ffc0fff206003fbc1e4e2fbf0eb540b1478f216d480164ad21ffc0fff02c4902a00e9c075503ad23adc0ebc0a2e030b017610b6039fc590e8c86064420652031ea426465bc10051ffc40974206010341dbe8ee60777011f8145c06160f5a816c04b2ea1c8582f22e7d639c1761145c06162046a18f818fc066605df8198c804019661ffc40804793a1e5854f48ddf4378a369c0daa0734038e81cb40b604aea0bb08ffe202e23eb90fb405e002d80c88476420cb6586c032dd0ca0321d031ea959d0cda0669439a21cd91b4e06d5037f038dc1cbe3b1e437e02eb90c9485230244013c4129c27da605cc2f2669c04b60a0305d85557a187554bc1ff81ffe074803ba03cbc1f2e07f203fc81d718024aac803c2216c2020c1b191b1e86c9434101a180d120692069701a20557c132e60e707fe201603efd0ffc0a2e201b22d5c0fd4b218191090039a4bc10b080668c0e421712b4438ea1c790daa06d6037881b8487342adc08641ae61564a1850d59438dd2fbac08a0f48be0d2000bfd8830b019690e628732473321b500daa06d6039401cb40de4042c21fd0fff074f2f836008c15a88dfd00347ff4ff620858207d46139b3083ff0f8343d1c38dd0e3a871e46d381b540dac0734039901cb8763018f20ffc0fff1ffd21ff50ebc868002d8bfb683ff03ffc7fe08542034001dd01f2e07f203ae2957c8e1c1ff81ffe3fea1ff4a3e5d4b303a9e0b629b820ffc0fff1fee01d71616685b80517842554aa08e3f46d3837184acac2ca0ffc05b10978a4bb83ba41ff81ffe078443c081df00efa07851eef074c83ff03ffc7f8e078443c281df90e98868002c1b2ef83ff03ffc7f7c075c43af01d590d000583030ab0b383ff06aa07f7007fd07dfa10c4a5e41a0023e20a2f042b84974886c1ff81ffc0fff03fa83fb91fde07f803a201d141dbc0edf079301f181f1c07d607d701fb00fda075a43c1212647f2c85420808a1cd11b4e0dc6042b82d9cafe43ff825e2857e02c2816080fbc8fc65f98bf8186e32369c1c7e0729039a3f7a9fb08fe0d14ee3f6e0afe24391fa44fd290a64151616ce0a2f1faf229dc10ae3f6e046bbf799fa106698477237190dcc8da706d7038fc0e680e670334a3378212a32de0cc43f6746d3838fc2bf897d9484a985186df037180e0408ef4b79822fc527c1c190daa06e42bf905d8442b8fd290a6405454bbda1c110e0c8e0e46778369c0daa06d6071f85f510e64072e084a85bc90be232de7e768da7071f81ca40e6810950334a57f10dc886e6436a836b80e5a0e671f9b0cb686e301c1011dc84910a8b06695f850cb786ff81cd00a1286510cd30a6647ff0120c7e168a170287014300f688f7742918117816ce16d6042b869511b8c8dc7437221b991b4e06d4036a836b81bcc0e3f0394837380e340728037001c180e5a0e67084a815155f443e6702973f04842bbeff82ec219b40c8a0c7645e7218b4ec044254196c8cb74ec00959c63b42d9c1ffc3e7946070b0950d8c8d8e46c7a1b210d928a2f034101a100d0c0d0f0344834fc1aac068c069b81aa01a5c06a5036881aa80d1010154c408fb847cec1ed21ffc3ebc07bba277c7db407a94292bed1853321474127e302644f3a190008a80cb74b6208ef8200229991ffc099e043b0fa39132e0454045f01fa17d5004f6427aa128812fc097f053382039087c09be1e918f5f87ff0fab47d6e07a94292beb48533213a00a3ac2b61ffc08761f4721150117c07e85f543e9f8200212886332080e42aa9777832e219000c840cb74330a1cc119cc0da70b4c16a285332197113dc84f64537029bc147c04c14330a140019cc306a4b4c010f0112e8dbe46d396a28477a5b581b8c8dc7437221b991b4e06d4036a836b81bcc0dce038d01b800e0c072d0733815157cce8cb6433c16e385178f8407cbe9a544291837190dc886e646d381b541b5c073403830399c0a8a8cb7465b23239684c15a810ec0916444ba2e390c4a3c340267323387ff01ed10bb08ffe1f1d262050d028682069f8f9240fd088be0477a37190dcc9ed246d3836b8177c0734073385d01a47c15301ffc3e42065b2f8fc0ca016b70f530e6746d701b988e2c3ff8196eb0d80320049dc7bbc10011ffc17b44ba201ea56472259d4a3728a984b2a0d3f435021a89202a868203420343c10fe06b8068b01b087c3c07e842a6015890aaa080e443711de87ff01624117c05ac4477a2a9c172c1ed242b122bb90bec0ad702b6015b495145f711b4e0dc6238b0a6647ff03ffc11bc0a1f1f0021260125e1d6a212ad25e1ffc0fff039f212683a2c10050ffc0ffe07ff8f7b1102c08170240812080e7c8745474701d210e942a8a16200b1d90d0030b34bee8dbe83ff03ff81ffe3ddc439ea39f80e80074103a181d110e8c0e8f43a4813b80d000586646f0a66432e21ff81ffc0fff1db781fd40fec0fee47f781fe01dbc0edf079303c9c0f8c0f8e03eb03eb80fd807ed03ad2b11477d6857e02c2816080fbc8fc6442b0ec8868c407e8467f02d787a2a8c0e1612a1820181e06c646c72363d0d9086c9434101a100d0c0d0f034481a481a7e0d560357035b80d9c0d37035401ab41b3e0d2e035281b440d540688155f0f57c4bee84e81ec00f6300f68985c5e9901474127e0f7744ef813d1744cec921ffc0649028a8f06479223c9702a2a14c01ebebd81052f0f7784ffba46832e23ff80a7c0a771a4ba1cc11b4e0df606ff81cd07ad207b44292019a5122e0ce6080aa67750cc285c2043782af80c4415d21ffc04f20c2e2f4c8127e04f007bba1305194e095e0a110ffe04cf0265c7a98853e053b814980a44349743da259e90e60985c5e99019401b4e0f774ba5a19e5a84429990cb88ffe1e9c213c80c9205151e48827780a8abc8b029403d7d139e0a5e07bbae7ed12be064e433a89bf87ff01ed130b8bd3207bbaf48de914100108f08a66432e2d06508f2052a02328bfad68be88af0327219d8101c843e123f052e76490a6647ff03d7d139e3d1907bba289876488a5f2cf50a665a0ca14a412be5da61ffc3c4e1e5481ed12f68bcad03d4a5d110a78053e051303ddd79780f5f5e802369c1b7c06f60b72810e86038225e0dd806f8071f81cd0212a05d8448b8e0042dca3ccd1e77a323c0c8c065505e7219a50c5a5d2e0bb08658464b019480ca00bce4334a2f3c0cd4043a0200af34d0daa07251e6ca18a009ca8c76425e210841cbc940b112f15f54b1901a082be086b10afdb80a86f781cb409ba8c76449f018a1e5ec17610e628732436a01b541bdc072d063b218a00c5a0c5e05e7219a5179e15f10335058c8af84100108f0a58a12ca85dd512be178d555f011e408ac0d3f492c011c50d0408ce37630a664274096754b2af1d20a2a3c895e48814c00a8a852202920f2690e608da706f301be00e6804cd10e5866997d12e0310c20e3961bec86fd46d381b580e6007227827070443832369c0daa0e3f03993c13829808505e40429991ffc0f5f44e78965478e807a94291010e9e33438fc0e6810951a4ba1cc90daa070602a2a14c80cd2964a0312965b82002c8e4454c3c4d443f821f8202aabdc134e020393c9684a002a7011549234f1911b4ef17a0dec073017d1231bc212a974309b90de6071f81338212a34974398a1cc90da806d506f701c1809b484dc42a2a255c0c4ae3760878f0ca0800847845d7a8a987800080e534e021b80940054e0f25a40c51a7e86a042aa01a080d0805de4352034581ade06210208a15d1090ca9da09b889c618ed0400453323ff8081c3c1203da2245c08860f5f44e7896284b2a11561e000aaf8101cacb00340a1a0d08e286820342034fc0d22178d08d506fe46ff2369c0da80e3f0398842557d14100114cc8ffe0221824981ebe89cf08ab0f000101c8681515301a080f528d3f029105e3476483dde175e865c4a5da12c00aaa0d3f42b121a080a9a0d17035c01b181b2e0d9e02ef220f90c5205fd4467041010cec327a1ffc3b9f1db983ff876e48ffe055b8ef1077848b5703f4233f85fa09095471fa1c811b4e06d406df01c101c9e0e57037401c281c5e072a1de7a110d9184ef14646089270493012402e188cae0328076002cf4a3360888c8c2181c0cfe5fa10a6647ff0621519fc05150ee5097605fa090954308038fd1b4e07301dd8ac0b864743b991f8d0ffe1dd481fa1627e054c1d9103f197720edee1ffc06491c062ec6871ca8f774292086140a8a85301ebf0ffe02d48edd076e207de45af3b8f9dc803d7d139e21a9198803ddd5f4007a9429125d98222b23087ff015a80fd0b13f02a60ec881f8c8cfe17e823038212a87204390a1b500daa0e260388815a40b343b7807afab0386572792e58788c5f022282cf82be43ff810ac07de467f018557e841ff81ffe3b2942dc816f00b7a05be05bf01db40f20079203e203e9c0faa0fdf03f801fc91fce07f403aca1a000b0c04ee0d56a38dd0e38871e46d381b500dac0712071f81c580dc2072e1da4221580fba8b5f76570a6642ec216c0765607dd484a818f10c7abb3207e7a2d5c764407e2561e018b01ebc8bce44e7818900f50aa3c58582c258200aecb9082a0826113d040145972c2d1687410b42068c26a0802840a764b056559100e1e847f3b23851325c09385bb14857f3490839421b500e384ad20ad40719071b817205d74329c144c196a196e8cb643231084883b8cb783ff03ffc75dc889f03b003b381d9e076e03b903b980ee88776077703a5d0d00058602770c2cd0c2a109543b4a38fd0e42885606d381b541c6e07361d7889e6475de8ed642da82bf8607e1db216ae2c290ed93057589107fe07ff8e0981d2c074d075301d500eb00eb6075b81d710eba075e03400eb25084c085603ab2160dd6c41761191c064857ef0b5f190c0c8842068330a42a00176173f88cb759ad219480ca00da705e721cd12b4429991ffe39d94607016c073f03a1a03ab21820181e2c254363236391b1e86c84364a1a080d080686068781a240d240d3f06ab01ab80d9c068c035401ab41b3e0d2e035281aa80d102abe1d11a15f846f485801a4803abd74ea0e9f44cb8275c74fc3497439821cc91b4e06d5036e8373c1bec0dff039a01ce40e0c071d02e8017510b8806694328014c819ec977b431403178613a075043a92273c0a52095f137f0400423c23ffc0a2a0a2603a8a1d4930d2855e68d50a6647ff813a074d68515051301d450ea4851d049fb0ad82ec2d25d0e60873143992369c0da806d5036e8373c1bec0dff071f81cd00e720dfe039c01c18746a84f203248277873183a4e432901940179c86694311b9bf87ff8e8e80ea0ba42453b829781ffe075242788257c13ee893e09830fff0bbda14900cd28ce6184e8193873f61d4a0a60177b4292019a518bce49614cc865c47ff81d4509e0051d049f81305615a095e03a92277c194e0508427a214a00c888cd614ed0fff1859ac8840a8009d71a4b83a7d1d5e8b5761610a6642ec23ffc0b0630b3590c013980a8004ea04eb81d411d3eb9320ef603abd0ea4895f1cfe21948179cb221065ba19000c900751428e824fc08b204c148e709ee991016ff8533214a412be140a1ffe39541859a13980a8004ea04eb81d411d3eb9ec45ab0b1a9612c29991ffe07565ced03abd729e32ca195f01d450ea48cb6449f814a412be0468064b01305245014160b54ccda1ffe394e03a8a16c01ffe397c42bf0160c46f4858003ab2d2401d5e851503248e630737c90954308031bc1c7e8da70398039bc7018b8e54292397d97d121cc10e648da7036a81b741b9e0df606ff81cd00e720706038e8e1d414cc8fff0334ae48d0ca00b7f048b814c8461e85455c92a14700a440c5e074fa1d41454c2593155f0413510de309d03a9214a412be178d469fa1a810d040684035481ab00d3409de0487211c0280c14f414fc06390637018e05f4487304398a369c0da80734039c0e5f40cd28650724b05c40ce50400453323ffc0a2a323742750275c0ea08e9f51530964c557c1dec03a9214a412be178d469fa1a810d040684035201aa40d580d16034d0353813bc0501423282338209a880e55ee028fc08aa04a00d6fa104515bec1f21ffe057e02c188de968c41d5a0c2acb0a1ffe04f21c9881d590b060fff05af8c8602068330a42a0013a813ae0750474fa962828dca2a603502964c0d08069a1c9b0e4c8757c116460e0afeb4437b063995f349787ff82adc70d4386c42ba82bf869200eaf42d80c8dd7112891772390734039c9a44839821cc91b4e06d5039a01c74256a1752461eb8011c70897dd721e864602e2014980c4a0672439c21b500e38d2727216b8dd45e781841c7f4e4010c201095431b0e3940e408721436a01b540e740736348938eb45e78323c0c4838a2464b019400cd2873446d381c8c1cae0c764314057d50d040d3f0358857ec701430e361ef38e502e80e38171c40da7071b85d482ec219480ca0afde71bce28a694296760e6817630cd3059171b5053c02990599c334c10051ffe360e46d381bd81cae0730065b214f8716886351b5d016910b4c84240231812407186075052c505e3508e2aac11a7f05d85c5ca1b500e40073505e72d2350c0c0e7751f684e582ec21be40e1404e543030ab682ec23ffc18ec86281c570bfb83a842999139e052904af85e3561ee8d3f449f01a08136c8d4f04cb09bf853323ffc0cb087304398a369c0da807340392019a50a6417634ba5a18d418bc075044e78257c61ee9d90049f0e0290bea8554054b856287ff81d49194e0a260b7fa1b540e3a0736073b0e1d061b0873046d3837d81bfe04f01c3a819a514be046e0a1305c469391095431b038fd1b4e0730032d2191863da19a61ffe237a58af04004533219711ffc0fff0273013a813ae0750474fabd644b14051d0a37224fc454c0d3f435021a854b260682034201a18557c0d17069b01a901a9e06c506a70357870723070422b022bc209aaaad44072c21c16ac04700258010f4107c8a764270a247d0aaa06740b9b04004533219711ffc052904af886a514ecb0f745ab022bc08e0380144072b2a5087a177906738173448fc1ff86716857e02c206aa146dc058111bd2161810ac07fc03fe83b9c1e5c0f9607db01fe40ff405b0067f8d188692007ea5b24a30380ba0dffa0a2a06490cb5040045d7a128c094405de4364ac0650d1208ce20b104701658212c9b9b417610ffc37c54331019180b8805d4471ba1c710e3a871e46d381b500daa06d606e781bb00df00709071701ca40e2c0738039901b84122e37d343290329c6c9c863103dea84f117be0a7e053b814980a4805995ad283d590f6c84546d11040143ff019690a80053c028a828982e1887b643dea1240685e0897585a2c0d83ff0de500f6c85150324817616f60865203280329c6c9c866942f801cd10e6c8da7036a81bf80df804f1023104fd82ec219696cb0073043992369c0daa0dcf0376037980df00709071701ca40e6807060334a14c82e9685454b86217f841dc852202368124008dc04cd236f05d842790245c08fa230f5b540dad06df28bbe05e782f780bdc05f01bc1a14f00a6436320cb507fe1bbc01ef5144c046e032d21cc11b4e0dcf0384838b8b86427fc6e5c86281b99233986eb88da706e781c241c5c07290b86283b96b0484de05bf896740ba8a5f7438e21c75087406d4036a837b80e6404dd429f065a83ff01bd81c6e073002ea2196916fe053e1ba3a1b501bce367c426f0257c099c373844db0233808e00f5655ee1752837401c281c5e072a0b86283b908c604de12ce897dd09ba84351b9c212c85960d9ea6e6c12586adf04784533211586af211f20cd28631439aa1b5039541ff86d74370f0334a1cd10e6a8da7036a036f80dec0e37039801ba00dda06f90385017512e18b5a505bf811b40f608976055b05e356db88d3f431481a086b048c972beb0cf64ba5a39d91cee873c46d381b540dac0dae06df01bd80e6006ee070b01be81bac065a5ad285c310a7c0976024836c482ec21ff86c9c85f605ff817f80c0036e11b5d02d3d08dc07bd5b74a369c0e680739393f056a06df01bd81c6e0e4f0398017510c4cdb720922053205a7a19a5349238be08008a6643ff0dae8169e85a44231812400b22065a429f0db100cd28735436a01be409ca07b042070273c12be12880948221f8407419710ffc0ce6067b239dd0dac06fa1a1781394694c225e1c5e8718436a01b540e6a0e7634c90baf43ff027586cb08f564647851b95fceb64e469fa18840bec8fb20bb087fe064b019480ca00ca706570d9390cd287bd45e7817b80be00734439aa39b96b420da7036a01b580dec0702038201ba00dda06f9039501bd40c62368744eb013a5b40cd2843d841ff8685e3680453b814c009ba349a0f6105455ad28293d099c26de4b3a14064bef0a665b320d9c10d04068a034c85808203e892e028f090e85d7a3ff81ffe068e035c01b140d8c15f54220017380bbc8bf60af10400453322ebd092c04650238ac0640d2485de4341025980d0249320a7a05400274819690e608da7039481cd00e7220ee34c905d845e7218611c7e8da70e4d07fe1a6ea2dfc174e05c41a8401ef56a3a07fe048b8d5200f6cb5c743200323c0b28059502c88d8c50a80354c5a4ba339820841cc208f0b62d023e21159b02c17610ffc0695469721a080d0c0d3f03428363c3c96146e03d8297dd0a60361b4329019400caacafe0ad4360e46d3836bc1b7c0dd7037b0393c0e6006261a4ba14f86bd2d7a20bb08e2e071f81cd00e7205a445e7219a50c0433da14cc85d84497014786bb406694328014c86bf08da70717038fc69065d2e0ad40daf06df0375c0dec0e4f039801898692e853e1af42118c60c8893f12fbac070b72416991c5e8718436a01b541bce06e9024aa11240890044302670106509b812ba175e85d8439a21cd50e6c8da7036a01b540e600e2f03908d25d179c865502fb0169908c630190940306485d7a17610ffc35940334a1cd10e6a873646d381b500daa0730037401bb40df2072a03908d25d0cb08540029e032580ca40bce431882f3c6b4a07b04bc6a34fd0d0406c60afaa18a42ef4110c092a84e5423684bc823c2299908ac04700457811f124d00695434b21a080d080d3f0356b2c182ec233980ca00532032c21cc11b4e0dcf0384838b80e6807390e4fa18a06b04049545a7a1109754c11e114cc846302070d5bd08ac2cb0423e212c80d2a8696434101a101a7e06ad0262a13110a6a09e60a03047845332d58c08f8901f434aa12c80d040692069f811c50a72131608008a6647ff024b80a3c04714349234990d28868203420343c0d0206b8036281a681ace080e42e7024390aaa056242b68576832e21ff813ac04e9694b0401428a8be890c9207304398a369c0da80df6039a037f809e2066946730d4dc13ee882f09f904784533219710ffc051c029103d5909d0178a469fa1a810d040684034a81b400d340d4e155f011f10cc2886f18402188808a809ae449f04fd86078b0950d8c8d8e46c7a1b210d928682034201a181a1e0689034901a640d5a0d9f069701b440d540688155f34f282ec2289861b08ca703982369c1b9e06ec06ff838b80e6807390334a11b814bc1c45424aa2d3d142c84420221818084bbc100108f08a66432e2d20530d2873046d381cd00cd2891706730d06408f886614327027780a422ac0040721154fa04d3610e6486d5038eb49c8513050a83ff0be8861b007b643dead204692e8540029e014f8693e34bf032c2d2711c6e871c46d381b501b9e07161a30a11240ba0049542d0b49b82ec219710ffc056a032a81918191e0669467302e7c0ba88e37438e2369c0da80e3f039c8727d1bdc07281a30a2f390c4c091703180c0700f608f5657ac8c1c57f3c24fc12bec3de0e688da7071b817402ea4c2d02cb4257c1eac893f61ef05d8465b232dd0ca4065003230323d5fbc2d5d81fc19a50c8c32de0bb08ba702e2019a50ca00532067b21961191e059105e7218082d24100108f087fe03040b0950d8c8d8e46c7a1b250d040684034301a240d24068c069701a2030d28b5702af01fa95f4407b65a0ca11e408ca2feb4457849a0101c843e107d0b566069059a1a27b4068281a141513bc88af24d10478453321a0d0d0a86840343034dc1a5c2abe023e214a808ca247e08008a6643ff0245c0ba005d4438ea1c790daa06d6039901b8461b02fa203dea1ed96832342f044ba10f0088607b042070273c2f1a895f0294834fd24820682040722338ba54100108f084351a0da34fd0d4086a2434101a101a1e0681034a834580d282abe023e2115808e296020467080e8bc5010e92fbc100108f0ac25455f01b191b1e86c9434101a180d12068a069701a2008f88456180ca2338101c843660bf07fe19cca369c0e6833f6048b88e250ba02fb45612a175157e8071d43db21b540e64be8a0ffc048319ef819a5173e065002ea21c750e3c86d5036b01cc80dc230d8065b21ef50a7c304619d68af20112eac25021d25fd83ff019a80c8c0a4e19d68cf20584a25fd560a8533c10ec1a41444ba1ac51ace86e043410343c0daa0695034a01cc830d2cae2080087fe03632363d0d92abc8434101a180d123046068f81a481a5c068803deaaaf861b084744398abf5c08b88410040f01b5054da8738061f867283ff011206734ac2543632363d5790868203430c1180d240d2e03deaaaf861b084744398a11500da869fe081cc8920ffc0730186c0be880f7a87b658230af20584a2c1519122533c348284a261ad0cff02ec21ff8655a337119b5a16a466f6863e063f019980bc4066503fea1f8109dccbfe0ffc337607dfa3ef809dcc8de0ffc337243fd218559a04cd2995741ff80f280f2e43cc01e3109dccbbe0bb087fe199fa109866c2863e063f01ff50fc084ee660707fe02d80cd0c0ffc335719a00cab87dfc17610e1a0730665507fe19a883efd1f7c04ee0d73109583ff0cd180ff4cd2a14cc8a570233021fc48fcc8600bb0860e06130bce827706b985a08cc2a0ff48fbe42772d048277331583ff0cc4d181c3324427701ff40ff40fbf45afb2ae82002c4fc58d8323519968203908b00a9e02502c5685d7a233c0960cc82159c8acf465ba32d917ce0604179d07fe198e83efd16deab2a568284c142f52bc182ec2cc550c7c0c7e0333017880cca32ff0fc130b359780fbe9975a13b8661ccbca4b142595586f330902168b41065d81034616705d8431f031f80ccc05e20332b2ff830a82dbc0cb0910b0e65061505b7819610e60873246d381b540dc0072d0216818f16460903520d707e007df32378216ad049859a40d1085a0b5f35cd07fe03fe01ff41dce0f9607db01fc40ff207fa07dfa17610ffc0b6f195721838184c0bce471fa1c851b4e06d5071b81cd85966042d03f526b99627e04e602748cadd098a84b00f6105d8595f032dd196c8646064781944194cafde657cbe8a0a0a8535098b1f13179d073043992369c0daa071d59290917600130d80f7b07fe02730275809d204c64262a3d590f6084b15a11042d612307fe055b82158648084e602a00275809d204ee03fe01ff41dce0f2e07cb03ed80fe207f903fd03d590f60b2941623a3038584a85b0626307fe02b5016a416ae07ea495a238dd0e3a8da7036a8387c0e240e3f039481cd00e640569193f23038196c8cb743281a5383ff08a984b2632594a5da12c01a7e8682068b81ab064d4b26b03f2a21f80aaa083e42380233860e08e66173cc98e14cc87fe186c032d90f7a8c96046726e782ec2c96d177c0bde032d211100ca006320afb05d8495797848200211e114cc880e534e0153810dc04a00f25a34fd0d408682034201aa40d580d160208a11c008aa08af023e28e6513bc0a5704af850183ff0c8ed0f280f2e43cc3237991b3215857f27d78533213a1356c16c190d416c191941a05589cc0020a4a68fa643c322f643525fe080305d8463f031fc0ba005d6471ba369c1c5c05a6492ea12411ebc100115fc2c152ed10732436a81c7495a441a50e5c86d6038f12b49859a42551c7e8da7071b92b482ec21ff80ff807fd077383e581f6c07f103fc81fe80b6031a846070b11d16ae07ea495a238dd0e3a871e46d381b540dac0734039c839380e6406e102070c74d63d607bd45130329c0cb48bde0323018610cd285fe05cf8297c67b429990ffc08ce18b8012c81eac84e80bc52a95c548e0d3f555f01a0808e286a903560c7500f6c89de028a819240a088c960cb5093f622b040043ff020390d028d0e434421a081a1e0689069f835580d5406c918e025e340f6085d0022188f5d552c29990ffc07bd44ef8c6d0144c0ca7026328e650cb48a6e032004f485d7a17610ffc07bd45130329c4732865a425182f780bbc85f60c31319758d2b155821b2a6a83ff02d5c0fd492b4438ea1b540e6430d817d101ef50f6cb0e842510128c934410010ffc315258aaa2d5c0fd492b4438ea1c790daa06d6039901b8461b02fa203dea1ed9127e04a207ab2c59462e0080e586e01a050d0a8682034301a481a7e0d2e0bc68aaf80f60847142318174008860530256707fe0467010e8089a843c02220110c0fca87b04ba52429cbc6c1001584a86c646c7a1b250d040686034481a481a5c0688155f02039119c310e422b04719623ac4c5612caaf9839c1ff8629e313d0fd50a6645ab8c4fc098284c4429c8b0950d8c8d8f4364a1a080d0c06890349034b80d10c1ce1a7eaac160f507fe18908c4c4584a04c4469fa1a890d040d0f034081a540d28c49e0ffc06c646c7a1b250d040686034481a481a5c0688095a261a40e3a87bd436a81cc986c41ff82568871d436a81cc85f4430d803db21ef5622a30f7455f3109823c21158621c04c4469fa1a080d2a9af608f0ac2546c7a1a181a5c9af608008478587bab0950d8c8d8f4364ac0650d04068603448233808ca068a069701a20101c925a08f90400423c213111a7e86a243410343c0d020695034a0aaf85fd68471423c8233892dc12c80800b0d9186e0afd414cc8692069f83558098c8539053730db848bacb08238a14004f3c1820b0242898194e32da08f08a664358a1ac91ace86b4434101a101a1e0689034a81aa40d8c0d57034a01a8c557c2c2502632131114dc30bf422b26bd84f3a11c50a00277e15fc0aa70ac3054c0b1d05b10e990fff023081d45122ebf9e082810060b60c26e092423ba1b4e59ee1b1eabc84343301d820021b191b1e86c9434101a180d120d3f035301a940d1004c144af812c809982bcf101d046e3b17082608030498604b0e37438ea1c791b4e06d5036b038fc1c3c072e595712b4471ba1c751b4e06d5071f83878159caccb159f051411df0a66432e214b414ae06614266018884d3c21bc0b84243a14cc852a0a070a66451f890e869fa1a890d040d0f034081a540d28047444572ff4831106618533251b9127e051d069fa4e7c350429990cb88a67051f0247d0b98198625f611c614ccaabe17f5a14795f641288208c15a80c7a863c466f8c0c10b90b0010e690a66442b02bf86068303f03b62c1100ecab04615e40b094299e1f9a4eca212581ace9a2111cf046504672fb485130329c3d6a16ff4affac2982a60c0e1181e06081612a61fd0aaab08a299e1f9a42b2268dd7fbcb23c605c0aa716128ac785d7241782eb41ac51ace8682068781a040d2a0694155f2fec849f84f493cc817400bac871e436b01cb80c7ab0120c790d2e5fa7040142090209c26ec1b191b1e8682034301a481a5c2abe08e30e375807a369d7df438dd0e38871d46d381b500daa0e3f039481cd00e50073209958959c3b0019621b4e1c6608f086814342a1a080d0c069206970aaf83e8611f208008a66424b2ff08200211e1557c047c423a29c2952ec31780c5aafde5922100208f0aabe023e21194238c11e114cc893f028e851b92bba8d3f435028a984b2606820342011f10d480d4e04379adf82002afd1652c77283d6a411a08f0ac6c16412c2283ff03ff81ffe07f503fb03fb91fde074403a283b781dbe0f2603e301f580fd8075a4497811f57de438fc0e68be921ffc2fb7155787a087ff0b3e83ef41005097c080f5f35230f5612a1b191b1c8d8f4364aaf210d040684034301a240d240691069701a2030d211aa0c7aaca40c79051503248cb7820028a9854ae2a4704072aaf8874c100514cc865c47ff0bb6c0c788e57439621cb51cbc8da7036a01b541b5c07090717038fc0e680724070f01cc80dc4040e048b8bb745dbc88de17a8a1098085a0412020a0209c0fbc844d421e01110088609270493012401f8c8f5f457f0273c5eb22f6357b28bc045c12862a0330a19a897e417610c082ada0cb88ffe0ba5819a50cd4066143150b8250b520b575dc106d04368a1a080d0c0d3f03428363c584a792e08008401453322ebd0cb88ffe1666070a820a2089e422721ea51f8c882e020b0110c124c0490027403d7d5df8862a03148bc915e50174b0334a19a80cc286d04368a1a080d0c0d3f03428363c101c85de4427012c0094213060bb08b3f030202b3c55b410010cb88ffe02b301f7910ac0afe178088c3d584a860803632363d0d9086c955e421a080d0c0d0f034481a480d7c0d2e036881af40d10185c0330a203930d207b44c76810741eee8ca75a9d05d847ff016a416ae2ef3169f05d847ff0bbb00acc2e9443ef221585cd08b5703f4219400ca4066945e72188c0c8c17d65a5605d847ff01f79156c885603020b9a12e9605a905ab819a50fd086460cb10ffe5d850a6647ff2ec8853323ff80c502e90472ba1cb51cbc8da7036a836b80e120e2e0394838780e6406e202070245c5d888a17050f8b638257a1e0a1ffc2ec1097887828200a29990bb08ffe046f0baa1084c042d020901f79089a843c02220110c124e049007e323d7d3b000afe04e78b8250b520b4f43010ab68200a29990bb08ffe1666070a820a2089e422721ea51f8c882e02218124009d00f5f4ec00ba510c042d2b156d0ffe05a7a15980b52b9b214cc8ffe031eab6e85c7e2ccc020701ea509d02e42446f0287c5c800fc6448b8b980089c8dbe46dfa1b811b4e06d4036a838fc0e520734039401cc82656256707afa76000cb08ffe02d4816c80fbc88565cd104fe568689fe820023ff80fbc8afe143c2b825584a887e20ad05d847ff010f008860927024803d7d5caa9d8046778180570b4b9451b4e071407172e238200a3ff81b7c070d072781cc0113ca5670417015980fbc8856057f0b8250b5219621ffc14bc0f052c8138430ffe02130b6385b168401453323ff85b7c0fc6448b8b7b90878088f02218249c09200f5f44e7810b4104e07de457f0b8811b4e0714071701ca43b000b4f42d422d782c4417610dec0e4f03980b8250b522e124328019483b00872a436a01c800e6a425e196c8b4f432c214f81c5ea567436a013691bce133a08f08ffe0fcd2b0950d8c8d8e46c7a1a080d080686034901aa01a5c185c16950aaf808f887b447bbaa92408e8848502420af90194e0659432487e8821683ff80fbc8afe020021005081c0412020a02098089a8dbe46dfa1b8157c20da7036a01b541b9e0e3f039481cd00e2c071a039401cc8265625670ec00b7240cd28cdf16df87e69584a8608082bad4b82b5019880cf2067a05c78125508c62dbf0fcd2af21612c3ff96a841005590204120222044d8200a17611ffc0aa603010245c5b14885703c12b6b95902057a47990ffe07e3210b4080285d847ff015a80fbc8ab6457f01c250e148e1646d381b500daa0715038c81cc00e400735072b02f3926561d80020a02098179e05f103118b539171eb54214cc8ffe050f8215c3c14b3301ffc091716a281f795b00044e562c836f920f42ada080285d847ff015a80af404430493012401f8c8ab6457f01c250e148e16470ba1c311b4e06d4036a81b581b5c0dbe037f01c080e080715038c8393c0e60102f06fb81c800e6a0e56038083778113ca56705e727600105c041505e78188c5a528b8f16a6ab5390b520b5725e72d4b3f350ffe0517878287ff0303c30fe865842a602d783f4410050ab02d28169902279089c882e02218249c09202d3346d381c501c5c072902c4076000b64169a0e1ab4ae1b7c86e046d381b541c7e0e1e1665816c8567c48a8533445942a2c2a7c080285d842b5016b80ab22cc80567a1c350e1c8e1e46d381b500daa0e3f038b01c680dc0072d05e7222790c7a85f1031181054171e1666105c227a0a2013c614cc893f028e89ee833c0669820022ebd094204a020e50ffe03fb241a50934072e472f21b581b5c071e03712a4c8200a17611ffc0fff06170b3710bc8061d02f081fd91d6e9069424d010c81cae872d472f2aa5d1b4e06d506d7014440dd806f10371069e40990844e42118110c25ecb36811fcb34a1ffc0fff03c901fb50eb2849a02190b28cd56c3ff81ffe2cc4079381d69125eaabe57c240820bb0855902a80bce821c82a7c113c9292159f040142ec23ffc596c849d024f01d3909340432026421bc50daa06e0038eaa4c824c0217c5946b2b20b680bae495e05d68200211e108ac08af20330b5f2569063d4994863c820021a040d581201101d08af101d122e0bb10e37438ea1c791b4e06d5036b038fc1c3c072e031eaa8f431e41a080d0c069206972ac782da02eb92446175a11ceac373bf5040043632363d0d92abc8434101a180d1208cf0349034b80d102c37101d046408f90dbe43712369c1b5c0e5e580b0d5646aba1a080d08069506932bd08200a219c086811361cae872d46d381b540e6807320fa206698533228fd5f2c29990d8c8d8f4364ab1790d0406860344824b80d240d2e03442c3b823c2363d57908686023311e98e150b13022749e64757421b80822868a468b21a080d08069506932c37834101a492c6c36f91b4eb0161a5c9d81161f27991dad0917023ea73b83ff03ff81ffe0fee4277075a83ff03ffc0e7c84ee0e91044543a50400561b843a8407410b0901c11e154b0a92a0a9a054c0cf1aafad161c068215e5a1a480d8090ea434201a5955f416b4175c85d642e212b585d7a303c0c10177a080086c646c7a1b250d040686034481a481a5c0688155f2a5e871baaa3c38ec2bf8299e0afe0eca28c3d1ace9a214e152c0c580908260b33040043632af210d04041d03588ac6824505c8871fabf88363236390d928682034201a241a7e06b1035801a2026ee0aaf4523073423c7066950f58bce820715c983632363d0d0406860349034b8557caaa63d56ab0a0b82243a175e8d7706bf81b180bbc8b0e5797086f0533224b8115caf620bb08dbe43712369c1b5caf4e080084784437021bc80cc170408e8890e469321a1034d438fc0e680e5e24612abe08e904a0043709a686bbaaf1835e42ebd17de05f80b3906c646c7a1a080d0c069206970aaf8473c11e1175e865c43ff03ff81ffe2b9e42c501634162e08e64349234991a4e8682034201a180d2a06b506bf81b180da00d6f06bb011f10bbc8bef02fc01675172c0b97057f815a00cc28cd70ae30400453322ebd0cb887fe07ff03ffc56bc08e74473296340a7405360537814e4557c8459022c02c580b180695434b234b91a5e8698434101a100d0c0d0f034481a701a7e0d6e035d01b301b4c068c068f01aa00d80068506c781ad80da4080e42ef22ab817de0bee02fc81675107c8c164260a129956be066142e502bfc0ad0044142b8a13404dfc18883364100108f08baf432e21a491a4c8682034201a041a2e069506bf81b180da00d7e023e2177917de05f902fc01675123c0b97041f01985101c85c0022c02a782c84100108f08baf432e2abf117de2b214349234990d040684034081a541a6c0d7f036301b401afc2abe023e217790bd205e802c72aaf00b80080e4330a33b80cec091f441b8b36820022999175e865c43ff0239d11cc8539155f211600d2a8696469721a610d040684034301a241a7e06be036601b000d0a0d8f0369020390bbc85e902f5017a00b1c85c00330a19d8166c860a420f04c1820022999175e87fe15700239d11cc8539155f211600d2a8696469721a080d080686069f81b300d80068506c781671101c85f8020f017790bd404c10c15047845d7a19710d248d26434101a100d2a0d7f036301b401afc047c42ce22cdd0bf00b9702ef219850bd205e802e0058e82168484c95a410c08ffc11e1557c04744473a115808ca11f223ccaafa119c04b20a09047853500a66822c02c7d1afc868406930a96008f08a66422c011d1163e84960d1106be8517010b0efcc10010d0206950407211e14e140474422b047c8227236f90dc28da7036b01cd00e3c101125690aa7023402cd9172c8cb214cc89ce3535063d4396a39790daa0dae037881b880858439a1b4e06d5071f81bc4085843ea0ffc0fff039f216183a443ff81ffe075a47afa3ddd0970052e050b237fd1b4e0ddf021604c98200a1761093a049e131f0a6647ff034581a9c0d6f03620104535beaa6c0ae90ffe35290458029005c3822a88bb552c4265c271429990d8c8d8f434101a180d240d2e023a21258826c11d108b0203a0802909c08782209c4c7c966453341001175e8695469721a080d0c0d3f03428363c098a9923547d044e45af904592c6847c828a828983d941001175e8692434a21a081a1e0681036301a892e4441b02ef42d7c994c2adc54662a2d43b681e400f880fa707ef83f9d3e4c14600ecc078907bf81f240f9a9f260800847845d7aa29d0aea2a0c42028101808a0045103b801dc40eea08e6434921a510d040d0f036301a881ace04c54a370648c1d8e85de44b3017f00ec88ac64288015304f1e3b5e08008baf54d521518151c0a8f02ee83df81f4c0faf03ec01f70080805da056321ac50d648d6646b3a1ad10d04068403430343c0d120695034f01a901a9e06cd0368035381ade0d5e034a01a8c098a84c64a3703d9d53ba899f02680133115ce978d05bfa9ac823c229990ffc29ce14db221bc09a2047c424b0a70411ce8c56024601194091aa6de08f08a66432e2188809a4066154e0811f1125c0474445701f450a2a9e3e08f08a66432e212580a5a08e7453b21194091806740270096f823c2299909aa8ae74537828fc16fe08e7423e211940f7085104b2f0400423c22ebd51ec2986449b012700f100f1f020182ed8098c8d3f435021a890d46868203420343c0d12069506af835380d2806b414c4811f14b1a0aaf0563a2b190adc0ade09a90a664437828fc4d3411e1175e865c548b0a5d852e6886e0250013190d40868406a701351134c861a028ca7c9832e219800fdc9f2608008478432e2a5410a320f8f023d023dc4d5a269254ad02b190a9a054c02b702b78523ea7d50341013150d02069503630203912ce40fa52ae04c54c91a911869fa1a810d040684114e235380c42417208008baf432e29f250c32061a02ec8a505522204c5469fa1a080d0206951460080e82002a47d0d040681034a82039525a8694468781a881ace04c54a3702b19096407b542a601ef10a20278f0fd30400423c229994e14047c4437828fc125c04d54473a353908380684035004c5868f81a480d4c06b10563a2b1915bc054c142d84d5823c22ebd0cb8851a030e27c98200211e114cc8baf432e217f0083c269c040721779207006814341a1a150c34061c034101a100d0c0692035301ac01a5c0aaf52c6811f110de9a76175e865c47ff817700cbc0cbe07fb81d75516c28e54341034fc28dc0f6e428a87ad40b609f5a08008681034a82039518028cc0262a51b82976095e025903db90f6287be42880317c088a052e0272a1be11b4e070407278395c449215160d4486a3468781a240d2806b40c3482b190f7c854c051309e3c7eb4100108f08a66420e81078098a86a2468781a504e14a2220a9c04a0114b813191fac8d3f435121a081a1e0681034a81a5030d207be4513278f85d7a197150f08bb702ee01978197c077507fb81f9915fc2898491aa75e524c81ac60800847845332a218158e86b146b3a1ad10d040d0f034481a040d2a0694035189a8c407411f1125c239e08008555040721a050d040d3f0358851b80ac88f6e42a6014541fac85d04395040045d7a9fb4509c2856469fa1a810d4486a3434101a101a1e0689034081a401a9c0694035a0a15d15fc25c342b2248d4126c049c02a60a16c134e8570134d0a66453781474147e9f2a0f1a9ffe08008baf4262a131928dc1923049b812814164100108f08a6645d7a1518151c0a8f07bf03e981f3e8ac6457f01ac50d648d67434101a101a1e0695035c035bc0d282832023e221bc125c057242430474823c22999092c08e74246012385774100114cc8baf432e29ffd15fc25d34eb881868186c0c37030e032fc0cba2807420f020390d028685434101a181a3e0692035301ac40d860d2e02b2215305018886f134f9044853323ff84ff884d5451f85c3820022b1d0d628682034081ae0101c883615df07c207e381f8530a41001175e865c42fe01078101ca69c0340a17790d04061a061b83f1d1adc0afe15cd0400423c22ebd080a04060228011440ee0076a447322bf80d24869443410343c0d8c06a206b38131532460ac742fe05de85538ac782e885d6853321a810d448684068781a401a9c0694026aa29bc0a3a045c08e92686135689f14081c9e8a08008a664363236391b1ea69c434101a100d0c04280349034fc0d4c06ad0352813152976041e020e01330158c8ac742a6015b815bc04d545378239c4ec427a61384a61483ff03ffc0f2207d44cd707fe13c7216e40f2207c503ea03f780fe287e142d802e780bac8e37438f2369c0dac0e3f039a01cb936bc17450e5410054ef0269213c0a10984f0a840902d809ae93b6c3ffc0e988efe42d8276785d7a1591158e854d02ef28a710bf80682069f84c593b1a109810ac05b0135d09db80f020eef03be83af92cdc9c2c4cd89da624ee84c243219268935e09b812cdc4ad10e3c86d60370903593b0261482dc016d477fc10014daa8d3f435121a081a1e0681034a81ab00d28080e420d016c008008478453322ebd4e1288de12ea89c2808f8848304970239d08e88463020e81150115c0456056322a5c0a9a05de42fb09c2d39d494d11c9c10050bb08b9e02eb238dd0e38871d438f238f91b4e06d4036a81b581b5c0e2e071f81cd00e2c0db6037081cb81c1e270f138909c7d0a920a960b4b271c1386021991c9c10050bb087fe045383b980ee8876c4597a2f3917bc478e1ecc92da42880f6f82de016f8165c3f3e4a6840d60812100625fc299a0802a6ba05cf017591c6e871e46d381b580e240e2e071f81cd00dc2072e137c810253734100514cc85d847ff815240a940a9603aaa1df515ee85a442d2a9acd088a0c960231812c80f5885290a0b07fe137081e040f0626d70f0926dc43ff03ffc0fe492ee0eb307fe07ff89b581d6e075c484a91e3842b90358200211e114cc8baf4c91813150bbc84b102fe0259c158c880e42b702b780d028685434101a180d4c0d2e03528133009aa8a3f048b847c87ff8996474bc1ff81ffe0f1603e003e5d1d4e92ee0ef9040142ec21524152c07b9423605a5820022ebd0d6286b4434101a240d0206c60351862052e441315083808e7424b269e822e131d8497047c851f84d5820021b190d9286820344834fc0d10188104072128026341001175e885602b222b1d0a9a229c4341034fc098a85fc020f1cbb83ff03ffc4ba68426042b010a8310286814342a1a080d0c0d3f035301a944cde85b103c081df00f06078443a623bbc0efa995a0802a66c0204a6688205040183f8a1d6125dc1e021ffe26651180229283ff099644cc087f24977078183ff099701f2e14bc0f0912ee03be01e0d32b41ff80ee892ee1d7d05b00977099483d6a4ad214cc8a26028a83bdd1dec893f028e8130912be12684266018844d3c100108f08a6645d7a1ff81ffc0fff12fe898501e9c0f0f03d4a3a7d1eac8f5707a7a126809dc0680057f0533c4b8686b146b3a1ad10d040d0f034481a540d3c06b8036301a500d461e4b12cf261a4461e84960473a11d108c8048e024602039103e04c444b7a17f00bf415e214cc87fe07ff03ffc09d025d303a103b580f1c07d007e701f880f860fc643f203ab90fca849a027701a004be2853e4bbd23cc089d0a6647ff097dd09d025d311bd0fc683ff03ff81ffe07a9474fa16187ab496fd14cc87fe07ff03ffc09d025d303c701f401f9c07e203e183f190fc80eae43f2a97514baa25db0f750917023e8960d0e8c28984bb00a5e0a8b0704438327ac870748610bc54966077f41001175e8afe0a678970d0d6286b4434101a240d8c06a30c9181315098c85de4250106c820024cd8246a203a194e5dee0ffc0ffe07ff83d381e1e07a9474fa3d591eae0f4f43d502bf8299e259e4eca21ac51ace86b443410343c0d120695036301a500d4618690f2581e990f4a8a260653816c00a5c5dee4b301de62bba86212c2b0917023ea393849710eb82d892ee8f5a816c05d7434b92e8a0695469721a080d0c0d3f06c79e4b85332125808cc239e0d24869443410343c0d0206c603511e4b929a255a82ec216e00bac8e37438e21c750e3c8da7036a01b540dac0e3f039481cd00e5007320b7fa1cb8212a0cb752b3818e93b008601031702f390c8a19a60bb0856a212507fe07ff8215c1d6e075c42e8255083ff03ffc0d00075c442b878492a621740080288d702d8817590e3a86d5041301b9023b416e10e4c10051b8c082608ed07fe07ff81e0c0f08874c477f22bf808580778529e095003bd83bde4a70077a4221817411ec414c014bc077a477ba2999139e095f0ec81d9387ff82378479424ec1270a285c0a80053c129083ab94a4e05d002d823d7822181eb50858079d50d4828983dd41ff81ffe05d1128da1fe949683ade0ffc0fff128aa11100eb8a2fe45df040142b5093dc4a0084121282a369c1b9e0e1f0389012550ad20af742d008f5c48968bbe0db20dbe022682199097c8bbe080287fe07ff815a80eb8a3d742090113547e836fa0802856a021001088092a86e8437521b500dac0710071391c48200a1ff81ffe05440808a1a000e68875c43f2a369c08888fba47fa85d00200a29991ffe24b9429e829f8216c84ee0275013b4143e075050d481d49499e244e47d5040142b5020fc09200866436ca1b691b6c8da7036a01b54438c8dfe038d01c74104c082704ff217590baa866e059305c887ff890d449668eb743f2211112044100514cc8fff122f220fc092024804222011180ea0a491074f22199143e21a9036ca1b691b6c875246d381b500daa073410e321ca00e0c071d0396815150baa86710291019a50c5c892645d605d642eaa92311b4e92060ad40e3f039a0427023c6872c439721b500dac071a0707243e82b5244087ff815a81d5c844303d6a878c08028a66438481c501c5c0734039c810b00f3a882604138287c435207ba50e32917c0cd2852402a2a1c151c1e86d406d7037f81c7c09fe433705d583311d998200a3ffc48ac0eae51eba1048089a85ad437d0401453323ffc488c23f7074f2287c48968da7036c8203c43343ffc47d4230103a9286143a848bac0bac85d542b5090f51b4e0704038c86c702a2c15a81b9e0e1f038901ce4483a849542b492f6853323ffc0ad409260298014c814bc2408120383ab90ea487504286886a41d3ca2eb02eaa90751b4e0719072b887280c2c11b80b91040142ec215a81c3e0712071f81cd00ad2109c0334a209c0828057d48f1a19b819be062c039622f390da807240beb24040fc90401420907728226c17610c3c0c3e0834a15f51cae8da70e2507fe07ff81d710fca85d1022223e982b508f5d47de8da706e78387c0e2421ab092b040146df23cc836b06fa834101b182ef4373cd1ec29990ffc23e1429e842d909d20a1f10c507b0853321ff847ac07bd428688f610a6007b050d4a3b491ea040191e904018200a2978479c85b502eb21c790dac06e14799040150df01048226c1cc865bc11e114cc87fe07ff82bf8299e230f0d79a1ac51ace8682068781a540d28047c4f55824b8475e8a17067f88ecc0eb8842c0f4723b0421601e88ef6c3ffd1d443ffc08e88456067f88e89474c239d075b877b03a948e90144c1e660a220a270f6507fe07ff81d710f468a2e03ff010b00f441ded0f4707fe03db21ef50fd48ca703249a5283ff03ffc0ad4238943fd219901d6e868002c3013b8e1048ba5142e054002a1014f046d4a36e11bd28df9461e0a2e46e507fe118021618145e1e120ffc0fff11ba81d710b003aba0ffc058602c087e583ff03ffc1d3c85860f4707fe07ff81fc50b0c1d620ba00fff118408d490eb087e1457f02898145c0a2f07bb23cf90f0088560a67876510d6885b0034484974256686a3022185e343d748d0d468c230e451701ff8467e1e8e0d028d0e43410343c0d7c06bd2ef90fff118788c8475741ff8145e230043c2216c00bac925d0d7304acd1c6e871e484a8110808860da7036b01c240e280e2e039481cb824881d7d0c790478453321a050d0a8682034301a481a5c047c44970115823941ff8461e07e5451301ee9435207ad4221811391b7c86e246d3836b81c7e0734072f04254265618f215fc7e6a1ffe0eae457f028b81d3c9f9a460107fe07ff88bc00eb0075c5177a8bf9180415a9179c3ffc145e1d321ffe22fb0513075287ff815a84352075042d8017591c6e8da7070f81c480ad2874e088886ce1ffe0a2e1d3d041149228d26871ba88ac38f41ff81ffe215210e881d600eb88eae4340017440b0022d8453323ffc3b4a074c428688a743a94100108f08a6647ff815a8452884e6085b213a813ae0750474fa76940e988856020704558454c080e4a5da34fd0d4086a2434101a101a1e069506a701a5008f88a3f0437824b811ce8474420e81150158c8ac742d802a5c0adc05d644d721c71127c06d4036c01b7010ee1066175e8681434421a080d120d3f036484ddc3246177a0b6077aa08008baf434081b1824d2203a08b0086e0250122687ff88a343b4a1d3208009881040721538563410051ffe056a1135a24980a600532052f01d410ea4a1a9074f289c51b4e06ec070f81c481c7e056902bea427023b48af7431601cb50daa06f1108404c9871b8395c0baaa1ed466f8185831ec17611ffe056a110a288bc1d3c88561122a369c1b5e0db7038201c641c6e0e4f072b815150bac85d54292014880b90887702c902c9c4492862c0317019a50e6c86d5039082f39095a10660bb0863c463ba17b8e13c3ffc0ad40e1f0389038fc0e68073902b48874c0ea0a18503a9288d10a480669431701950e4fc15150e0c8e0e436a81b58f56c88980a8a870447072369c0dac0e3f039a01cb8900414900a44221b46d38393c1cae21ed4317018f118ee8612384f0e3f039a0427023c6872d436a81bc4d0143ffc43ce0e9e50ff2369c1c7e0734084e0478d0e58872d439721b500daa06d6038181bc41c1c071e026521515414c17560ad40daf038101c100e320e37072b815150bac85d5433881721149e85920593887b50c5c87aa0cd291da49188736863ba136409b010660ad404be042b0877d1b4e0704038c838dceb2c10051ffe056a070f81c480ad221d303a8286140ea4880f023721c682230317c2bec85f44372868002c3013b80ba0872218bc708a0b6a1eb50bad1eb502d805d682ec21bb01bec0dff02780283d0a12860512ef06e148db21b581c1c071e3acd07fe03f881f950b02044402e8a1a882b50113924448dbe492ea369c1c3e071202b48168057bc21590c2c17610ad40cff10c8811391b7c8dbf4370a369c0da806d6070f81c480e52071a070701c780ad205d642eaa15f515ee85b5219307fe029e842d909d207b04ed281e1110ac218503dea16c008dc4ace2f1a8d3f435121a081a1e0681034a81a50c34c29990ffc216203f2a1604088805d1067f885b10a7a10b6450f814300f0887bd42dc02358959c29990ffc21564e1601139143e050d03d1a1ef541d843da14cc868002c3013b8257a2159450f885603bf21e761dfc84440e161e4283ff01f950f08858121c707fe07ff815d415fc202c03f881d7119fe852641b012560b6084fa095267da0e68873646d381b541bbe072121e1054546d3870482d88784906aa174109cc176117bc05ee0ce50a6643ff083ac420e8a770298012440a640a5e03d821ef5421607a34fcd01430139e095f03c22764011dc9d9346e32371d0dc8988146d381b500daa068146fb01cd01bfc071d0341013c40cd285d4469f817100cdc04c243f5224f80a9809f708ff07b6861386a843ac272e6084a12f60ffc20fe03c227e680f468c270d508309c3a5e72e611ae08ee46e321b911b4e06d506e781ca40e6807390fae812550cd28443107701940e4fc17610bfc319a184e6cce0ffc053d085b27e680f08a0e346d383718afe4373d06ec23b9092a86e4422501b54f034769511ae044a092b0e3f037910f082210110c3b5012f6080287fe103201e113f3410b603d1a81f4416889260299082f40cd2a072065b232dd0cdc05d4471ba1c751b4e06d5071f81bc4f72c1cd10e6c8da7036a8377c0e600721065b27b9465bc82910e628732473321b500daa06d6038181c180e3a06f202a2a17510994867102549a5582ec215a8196c8cb7502d082411b4e0e3f039a07b950cd286f04378a327c0da806d505e721c680e3a0c8f36b305d846df0377c0dec070203820393c21d084ca4f72a151534a205f4027c81c85149e8897436a81bd0dc7c249c0ba404941039832d9196ea06a0f898414d239e7b9608028732473321b540dac06e003790225d082c132a196c8cb74f89833783dca99f20a8b05d0102808150196c8cb74fee07f491b4e0734097e219b819bc05d442a2a38f91b5c383e0e608da7039a07d3cfd4c1ff809cc10b6427481ec140000a6643ff032d9196e8640101aa19b8191c064602ea21ed90fd4871d4287015300daa06e40477a1150220e040e3ae9203246d381cd097e415a81b8c0719071b823bd3f8e17521ffe056a034007fd5216c84ee03ac016c03f34074c4ffe81740402c8da706e301c641c6e07300477a1751196e866e3f8f056a071f81cd0400a06694c1fa1cc50e648e67436a01b541b5c071a038e81b980ba8927e11df05d85000032dd2cbc0645179d0e6746d701b98afe418e4212a8e3f46d3837181c6e08ee424905d687ff815a83bbe1ea90fa103a790b601f9a03a627f79212a8e3f46d3837180e080719071b823b911de84920248817513f3615163d861fd8424887d3d11dc90e40e691fc60fe92369c1bfe0e3f039a1f8582b5037180e080719071b81cc011de854542ea232dd19bc05950b91056a0fdd2369c0e080719071b81cc00a8a85d4465ba3378191e17220bb0856a071f81cd03f520cb743228323c0be206694b7921cb10e5c86d4036b01c680e3c6d660ad4073143992399d0da806d506d701c680e0c071d0373015150ba888ef4338927e8200211e114cc8856050f8533c3b2886b143592359d0d68868203420343c0d120695034e835bc0d2806a30f2a047c823c229990bb08fff05e727d8c0e988856050f8533c3b2886b143592359d0d68868203420343c0d120695036301a741ade06940351811f13d561e59449701d490a6008e7425d03298cf8c7d3c2fb206694faca1cc90daa0706038e815150ce217520bb08cb6465ba180419bc066d02a2a31d91c1c86d60e5d04910299023b90cd286e4437321b541b5c071d0733817510cdc32de115c11d20c2c05b03e7f0436121d05d84f90a1cc10e648e6646d381b540dac0e3f038301c740e5a06f20265213253e5005d4425502f390c06094f063b2337cc72417610928105342a2a19c018ec860321d90cb6465ba7c2d0ba404940f8987b951bbe86f146d381b5420a68706066f0545871fa1c851b4e06d5038201cd80a8a8cde0cd305d84f7aa369c1bbe0704071b8393c1cae04ca4f72a17510be80721433701b540e6c06694299033bc0a8a894f0e138c7682b5038fc0e681ee5437821bc50da806d5038d01c740ba8866e0334a17210a640c8f2ec705d8426527b50264c17611b8c86e543732369c0dac0dae071f81bc81cce04ca4264a32d9196e860502fa0bce82ec237190dcc8da706d7038fc1cce0bce46478cb78341a34390d080d0f036001af4c1f41248092808ee46e321b910dcc8da7036a836b820a6870607338151519bc32de1c6e871d438f2369c0daa06d6071f81cd00e64072e23990a6642869863853321618257a1df902e8079103d3e07784f15a1434ef6c100108f08a6645d7a19713c7686b143592359d0d68868203420343c0d120681034a81a901a9e06c60368034580d3a0d6f034a01a8c3102047c4f2ca14e00a680a1f028601de91dee8a5e0f31020390a9c04360f3381779094804114243022d80ae88eff4310018840b6a066144cb849742566862a021e04e08314812c4137e84c34250099785d7a12c010fc04c344df21385132e8629025085de8200211e114cc9e4b03bd224b811ce8474422a81158090c0484040721070ef3c100114cc8baf4a5d84ddc139e1da0101d1ae90221811391b7c86e043712369c0daa0dae3b87040045d7a1761246a12330eb882039299e88560f16a15340a9805de4f090eff85d7a78902ec42ebd0bb087784f02876783ae21e1802b0215500bbc85b002e802f3c35cc05d645e721c750ca406d52dff0baf42ec215340a9805de43cf217d80b6a1ae6084a82f39191e0cb7439821cc91b4e06d5090d81c742eb411e10d628d6743410343c0d020695034a04cb808f898633bdb08cf101d0616089e843a11b4e0e3f087d21bc50de486d5036b01cb41ccc47320f3285b002e80329c0bac90762dff0a6645d7a1315098884e802532153417ae15d208f0865c47ff816e816ec0b77047b01d610b0c12bd03c0276e90d6286b2434101a100d2a06b80363035bc3b808dbe437021b891b4e06d506d7038fc0e680732072f11cc822722279087804350577241102b9476783b3886814341a533d0d040684042b035b80d720f3e488b01139113c843c021a82bb90aba15ca0bb0860603029a4882e8016c411ae08ee487b85d68263212902ef41538085215920800932e0919080e8334a1950393e9a48462b8ab689199a418a67815910a9c75d20d6891564344810a80d46131608028a164284a13c1221485240211819a5393e8c5e111d06860d7905d8467781804633c17613ac40c6743009a4882002100809401a4148f284c68200245582466203a080086c64364a1a080d1206b1034402039246605550d6f07788887854582a2a17553638175a19de69220ffc0ffe03fe03a3c1dce0f2e07cb83ed80fe407fa07f7272e80fca847d0e9f06aa035648fbf4d73238fd0e4285b406d381b541b7c0704071b81cd8089c901104930249c0a8a85d5433890668200a2bf819fe1d2f429802978183c1b33471fa1c811b4e06d406ef81bb437a4263a175e87fe060f06ccd1c7e87204390a1c891b4e06d4036a81b581b7c0ddf037f01c080e080715038c838dc0dd006ed037c81c000e54073a037a01cd80dfa098e42a2a6db012bc07b0463307148112e9cd20e78852f83a06843a02aa04cbc7ab41001080287fe025ea1038082a082e0e31020390cd286814338833780d041c25035881fa90a98158208028baf43ff0106810fc0555025ea10e8082a082e0e3103d590cd286210338833780bbc9c2503f5215300ac09a974358a17240d040495468b8118c11ac083e442787848200a1ff80d8c86c9434101a240d6206880e5e210680aaa04bd42b021054105c1c6202a6019a50fd48671066f016d42ccc49fc2004693c2ef41604e16c1001175e87fe07ff07049126c061603fe03a3c1dce0f9607cb83ed80fe207f203fc81fe81fdc9c4442bf01604355087e5448b811f4393a6cce0cd2905319ed040142ec238fd0e40872143912369c0da806d5036b036f81bbe06fe038101c100e2a0719071b81ba00dda06f9038001ca80e7406f4039b01bf4131c9011030006db018cc1c52044ba10d437a60545421d0100508f087fe07ab2203c081c082e020a812f538c40669466f019c438c29c2502aa01fa90a981c1742b0217048f441748e22c11e1175e87fe066f019c40a481c2503db21fa9094a054c02ef2705d1b1e85c123d50490022102498124e04bd42a2a71140cd2867102920175109e006560a13065119ed05d842b5011f435ba0bce471fa1c8535cc8da7036a836f80e080719071b81cd8089c901104930249c0a8a85d54338816d42e446ccd1c7e9021206b0e5e46d701b8881ac15a80ce0313e0b30859942cf1a3d829804e482c110358834a1cb10e5c9051036a01b580e34071e0d7885d68200242990ae885550ae48d6e83ff0703d0c2c3a3e0bb087fe07ff06b213678857e0d99a38fd0e40872143912369c0da806d5036b036f81bbe06f6037f01c080e080719071b8393c0dd006ed037c81ca80e7406f4039b01bf4131c901104af0180025b41be743f6a16183f9410050ffc1b5842c0816180ff80ee7079703e581f6c07f103fc81fe80fca9bb2048b811f436d807b04de8a2978101e12f60a8a851c0de38225d086a0a6643ff0103808741b4b36930478453322ebd0ffc1b8f07ab21038139c1b4b04d7221bc08f8901f434aa34b90aaa0682034301ac41b1e12930ac1055437610681101d0a66432e21ff8122e047d0db6031980f6086290dc60225d087809260493815150a381b8f07ab2273836ac09ae435321a081a9e0d970368013850bfa852c064b0198519ec066a0cd3056a0d1e21498313410d40890043a02002100514cc87fe07ab2203c081c09ce025ea29780a8a851c04d721a991a9c8682034201a040d7006b2040721581158e887e082024cb80b920784446b04958200a15a8088604b802980225d09e20545421d01054099a04e44318a19880ba40a4f427ea32bc0c9205c80ba907fe07ff1a65823c221bc08f88695434b21a080d0806b1035c815810ada2bbe08009b47175f0f5644e709ae8353235390d040684034081b180d64080e42ef215540a9a1582366c8435044f236f91b4e0e3f36671b1b4d7786cbc0ffc1b30430b07fa8d2285d882b5038fd0e428da7036a836f80e080719071b81cd8113c844e480884125087209260493815150baa867135e10a6643ff03ff80fec0fee476f03c980fac07ed0d41a44e023fe0e3f4390a6ba4113c844e481a81e091b4e06d507afa3f190e080736057f0249820220545421d014700f5289ce04d721a991a9c8682034201a040d64132e09191a4182eaa16b42e441ff80fe49a7e4340038fd244e6ab61c7e8da706df13c4871fa1c851b4e06d5071b81cd82022412633cc299a265c2b1e0bb085fe05ff01800131c8ddf4378a369c0daa0734039c81b800e0c071d080881139124c092702a2a175519ec4bca354a9aa80d5586ac91c7e872146d381b541b7c0704071b81cd8089c90110d5684125124c092702a2a17550ce205b520cd05d843ff02f3921380c1f1f7f05bc02de85d583ff01fe9185c3efa0ffc058602c20fbf83ff03ff81fdc8c2e0fbd040142ec26a250c3a1a914637844e0816c34f80d50096e09c305540314849642b0435b80d8605c30ae905d842b503078179c8e3f46d38393c129e313a34de8da7071f81cd020221a7b03ff03ff80fec109c1fdd0dce122d07fe03f8042703f941761348a840142ec21ff80c3c07fa42c3031dd1cbc8dae0371102d86df01c080e080e3703ff03ff811fc047d02548698c0c2c3fba19ec19a60b606986124c690a08029a5b020b0225d124c0cff0a8b0a7f0d288225d124e05d443388253c527c1178477c1918334c16c032d41058200c3238334c1b190d928682034481ac40d1069060da81cd6169e85a842d68588860f0bce8334a2e7c67b4105844bc1001101c932e297b087609b9046e092b0448022181338129e26de346a68760d288d0f1acf05d84d0f01515343e8ddf4378a369c0daa0e3f039c81b800e5a0bce462b8327c18ec8cf6426c8249c44bc1a0890e4343c34a412a82654253c2654253ccfb410050bb09a0102160132909929a0646d3838fc0e720bce420b0315c0c0a19f0067b2151508fa09270527a225d0e0686d41b7f070203820151508fa293e0952132a0bb0856a06efa1bc10de28da7036a01b541c7e0728039699e9838321b540de2042c0995105b0e0d0463142d056a0382a38390da806d6039401cb8c6ec313c179c8c5718ed09ae426b2273826642ebd0ffc05de4304a1b190d041b3214cc8baf42ec219711ffc04be0c3f03ddd14be19640cd1230380c100c0f02ef228980ca2177b43632363d0d9086c9465b214700d040686068781a241cce8692035301af81a5c06d1035e81a201b5c06614c4081b98335098fa429102ef80f528917027401888202a886f04d7213003192668e14cc8ffe03da2143830b815fd0f050ffe0ccda285c0a2005120bda221583c143ff8331a8426042b062050f048681434421a080d1206b103648601c2fb6604a08008a6645d7a19711ffc14cf0c42a52210d6286b2434101a100d2a06a406a781b180da00d4e0330a19442ef6851c029101ea509d00622048b8405510de09ae426aa1284094004cc42ef2203922ac84b10314821f80a6813861ffc0a2603288637032bc885631f70a6647ff06569143e63ee14cc865c47ff06440310a94c40a67852210d6286b2434101a101aee06c60368035f80cc29935431b042551c7e87204390a369c0da806d5038201be40e7406f402a2a33d90a4407a942668249c09d0623e175e8ffe0c90017790a9a192303d4a14880a8a8706436a81cc80cb28640032481fa10b80059a24f30a66427401284263417611ffc056a02fb04ddc179c8f5f471fa31781b4e070407278395c0a8a8c7642910c4f85d7a19711ffc0c0e03040303c0bbc86c646c7a1b210d040686068781a480d7c06d1035e8198531f407b44c2e02d9c3c14176131da0659439821cc91b4e06d5071f81c18179c8545462b81488c7243ff80c80064903f4215300b80187f42c722a9c587c15a80e628732436a01b540e50072d06278c76853322ebd0bb08ffe05df02f3c0c200b6703c12287c10ac18c903da25ed1181e05de4363261710d041a4a14cc8baf47ff019200cb2873043992369c0daa06ec06f301be01bfe070602a2a14700a4407a942668245c09d018ad02ef2303c2988188f49bb8110c7afc100114cc865c43632363d0d928682034301a240d2406a6069701a940da20688080aa1985125c086f03110239d08e884d542318115409988a16440721378083425de1ffc14c40a6781315098c948844af01280138e11561ebf0a6647ff01ed10a1c5ed20800842a20e711ee175f0a6645d7a3ff80a18183d460701820181e05de43632363d0d928682034301a240d240d2e0344061a40f048b6730b1047845332215830c6047c423292fd820022999125c08e7423a2233808aa203a14cc93dc44970115823a428bc3088984b46d3838fc10ae15fc42ec21b992df88dae02f88399c65bc17611cae0730065b232dd19de05f118ed0532042b85f651b4e073003280cb68587059c8200229991ffc17a603c125f2d084c042a0214020390d0286834342a34390d108682034201a181a1e0689069f81ac40d5006ad035281aa80d920a2f05b385fe40f6898070c09214a00a620f5f44e78257c09849288449f818a4132e26fe2fb28da706df037180e0407040477a23b90a8a890f0b720a4f85d7a3ff8179e061002ef215500ac0854c03f42323c196e8e6746d701b98b02c2ebd1ffc04f204ef05fa1179e0648030801779196e85540733a15811b5c054c037304bc03f443ff82fb68528029883d7d12be05014231823b91b8c974046d3838fc84ac5f651b4e5f5a0bb08e3f091597d486e3022fc477c17611c7e0739084a82f392e800c9f04772124867b43ff82988178a0bc681ea51ebe8531062f028bc2f68852202a2a1c111c1c8da7036b038fc0e5c1095063b218902eb88b6e2f650ffe0aa407b482b5014880a8a8705436a01b600e10085702a9010e812ac08bf083305d847ff021582988178a03d4a5e310a2a05220bc683d7d0a620c5e02a2a1c111c1c8da7036b038fc0e5c1095063b21890179c8c9f2e97165d14cd0ffe0a5c87b48533213a0098c84c5425081280934417610ad40e1f0389038fc0ad20af642ad0bce85878b1e82a2a5380b7fc10f808d25d2a087c0469107d0a6644e78257c0a5204c5469fa1a080d2a06a406a784055132e087f137d14cf101d176346d3838dc0ba4175a0bb08e3f039c8414c179c8c57064f8cf682ec214540a8a870443832369c0daa0e3f0b7fa327c5e74100114cc89cf04af81315249415c91a7f07392b61040043408345c101c8555212906860d0b17372da50721426721b5437a417611b8c86e646d3836b81c7e0e6705e72327c65b419402dfe86d5037001ba40de80def039681cd81cec053205d3033d918bc0c570317013382e4096f6431a038fd196c8da70e6105d84b84a5c550e608da7071f84254179c863d444b012b04dbc5bc9196c8720431b01b500e140e2f0b86212409eec1255169e844222cf05d8421d02279136e86360256032d9179c873046d38e3f839081cc8212a32da0dc886e6436a836b80e5a0e672de505d843120476cb77c5b9047744254196c8cef18ed0400453322ebd1ffc155b0b7283d7d139e14bb09ad04c6826f15e282481603843b01494117c08570477a37191b8e8da7036a01cd01b9c091642e3066986f721b501b8e5a9a092223ba1ffc167e03c125b050c2016c246d381cd010ae0669446b8191411dc8cb74373236b8733c3718aff4599c0cd28526031285ae91b4e043a2d450dc6037b05a94a03421d80a4a12f84b4c05a891b4e0dc6037b0397c0e6016a5099a2189418de0cb74325222f810ae23be08028827041788ef82ec237981c7e0734042b84254179c8669431285a38b2f418900c20168346d3837980e6808570334a1914196e8731439921b500daa0dee037001cb409b88897463b22718267417610dec0730099a217d065bc3ff816ae167a0fd10730196f164a0b33819a50a4c062503230596d212a8e3f4390a369c0daa06f6038201bd00a8a85300267010e826e417610e68873646d381b540e600721084a82f390ca432da139e095f098b05d8465ba1cc10e648da7036a838b81c7e0706039682f390a8a8c7643290180809280491169f05d845df018900c200c8f065ba1cc10e648da7036a81ca40e68072d0334a18f518ec963802c10c67829301914196e8732436a81c1886241001175e8ffe069fa1a8d0d040689034081b181b2e06b402ef215500ac48a9702a701530101c87e844b3817f5192c10950647819610e6286d40392012b02fac2999175e851d0274024fc28dc95dd4931a1a8d10dc05700344857200d6805de42aa1031823008ef82071268821d0897825101538208c215c47741b5439b428bc10ae08d711dd055404b30158909888a97049f05f585d7a1b181b2e12ae0bbd093e280d0a6645d7a131909888a6e093422598115e05de436321a081aac06ce032209ee87ff030fc2bba07a9449795dc89568a668312018942b9e87204390a1b500daa073a039b019a50a600c5e032815b082ec22f390bec062d021d0110cadfc4990407410010d8c86c9434101a240d6206880818a155440743ff82b5e07824adc819a52b6e1cd20a6215b546d3836f8a8a417610df007390272a1814174c33da16ac10950329056880cd295724298814f8135e0cb6427221cc11b4e1be2175e8ffe039a21cd51b4e06d4039801be4196c8658429e028980c8009170272a3ddd12bc040e0ac3a34fd0d408682034201b181b2c05de42519335820022999175e84c44262a128c0a7205de43632363d0d928682034301a240d240d2e034404055101c8456046704718334a33980a62155b07ff02e9819ec8739473ba1cf11b4e06d606d701c100df40dd602a2a1395092a8a2604af0118c2aa83dde1a7e86a0434101a100d8c06d006cb14df853322ebd098884c54251814d40bbc8d8e434201ab41b3e064e0a0b0ffe0a5c81e09093212f142bf016080b0a0fc643ef2531028dc07a94a67852210d6286b2434101a100d2a06a9036301b401aae0d960a8983d7d08741518042b833f82a4c8e3f46d3951a8a86a14982a348da7039a019a508860c5e044ba1b891b5c0e5e29a10dbe022188978a87a369c1b7c0443042b889785332273c098c84a222ad0e3f039a14df820023ff810ae150146f721b501b7e08974221810381ebe94bb101d0400453322ebd1ffc04dd426e224f8098c84c444e7829b812bc0f5f4a72a369c0df00e3f048b814c0088610154272a4e00269c05de44072259808b44e6e1b7c0e57044ba271827e253420daa1c1a175e85d8432e230fc0c48062505e7219a50bec0ce602ef219850946054d032085ed884a8c7685d7a1a050d108682034481ac40d9205644563a15340aa8177a1a7e86a3434101a240d0206b42911080f0803054e0ac90a2f257b0a6644e7914d820022999175e8ffe0a312147808ac092e023a21a491a4c8694434101a101a1e0681035481b181a2c0d5703510359c28dc07a94a4405205291e080e4a3984e000bbc85f609bb8259c1ebe84c4462f0317c127c13c307e324cd83ef42ebd094413aa021b027b90bbc85ec0823040047ff015f80b04058507e324a5c3ef41001175e947b0a00020392754177a175e94730a0f01779094604c444f3a12c84efc38fd1b4e0dbe0497810e8a35c299909d0093f098d0ffe044f21135085a044403ef23f190aaa0afe158f040045d7a3ff82682137409cd01ea527b813ec0a02a100828a005de49bb850791ebe8e3f46d393e0820022999175e865c43ff03ff81ffe04a30263213110a7205350537012c8106c041c020f0239d0d248d264693a1a510d04068403430343c0d2a0d36035481b400d1a0d5706b781b101aec0d67080aa247d13be0438027a2190c17ac05ec032082b180cc285c302e602bfc2ba417611ffc05f609bb8259c179c8f5f426221890127c140a46d381cd02022043a04978110c18ee927b089b0dae0dc506f6072b831dd14fe043a09bb040045d7a50000bbc93aa275f0a6647ff0128c098c84c444e7825781ebe93f1067f042540c788e5746d381be09f741c810da806f902980110c272c2999175e8ffe09ec01779094613804263238fd139e0da707afa36f8125e0443021d044d823c229991b1e938427270ffe02fb04ddc27540f5f462f0317c1f8c93b044b381311127c13ca09c087de89e1a38fd1b4e0dbe0216824bc0886113a0bb08bce481a01890087413b7031ea29fc202284dd439a2369c37b4395d1cbc8da706d7041ac0dc4042d08990400440721a150d0c0d2e048b9015853321288115e04c64262214e414dc0966023a21a491a4c8682034201aa41aae09df13cf0a66469fa1a89268686820687822bc9904100114cc86c646c7a1b250d040686034481a481a5c0688080aa2039092c08af08e913624343012588f4c2bf89b3429990bb08ffe05e78128c179c84c643168273c7afc2999139e04b1098b040047ff015f80b04058507e321f7926cc132809ac220390aa80681482c8ac78533248cd0d62933a1acf06c646c7a1a080d0c069206970239d08c84056094404a320e5040045d7a4ca0101c8681434421a080d1206b10364929485d7a3ff812ce04b002ef23d7d0d8c8c5f034103f190d624cda0800930714cd0a664274024fc266684c6469fa1a890d040d0f034a81a5097fc2bf8919c15342f6c149426ec29990a3a04e8049f931c831085de82002213c0852203a24a00c5e0cd3107f0bb10a664457815380ac886b146b3a1a081a1e0695034a04055092c11d208008a664263234fd0d4086a2434101a101a1e0681034a81aa41aae0694040724055115e049604f3a11c508ca277e1a7e86a243410343c0d020695034a02039202a8464024b08e78328066984f7234990d08355e145e08572393062e057b2168c67b416643f4419c4334c28bc977c1184477c215c95ec100525b684520453023fc09000ee60517811d91b8c86e443732369c0daa0dae071f81cd00e5a0e672399085725b10a36051b85458962228d8146e07ca0517815150e0887064707a369c0daa0dae071f81b900e640e3e084a823b9196c85a20bad0401451784af50b780bae438ea4ae438f447fc8e1c1710829410c0905c41842eb41b540dac06e40370907985cf866982e805d682eb238dd1b4e0dcf092b05fe179d055424fb051d0274024fc098c8d3f435021a080d0806a406a7013304d3c2ebd1a7e86a0434101a100d8c0d6f02ef215342ba417610c0012f20ac8923302a7080e82b2215342ef441d4370417c04db410012510080e421401554098a883e493c0d3f85d7a1a050d1086820344834fc0d9204c2425185de8207080e823005c884b305fd82e804958371236b872f42c3c2c741a0868bc100114cc84e8049f81309098c84b202150203924d086814310817b50d041b2a0aac177a08008baf42590259883941a08340c34fd0d408682034201a901a9c41ba0920049221411258101d04360823105a0af10478425104929085404360262211f123cc34fe0bb0863c431ea18b484b4492840741710334c12880a9c042a026224890208c1a1068b4176122ce120c156d06814341a1a150d0406840343034fc0d5006a50261226f9127e265e0a9c042a0ac9042802aa8ac7836a8721831e218f50c4a06240334a315c5e74257c0a521386214e1ab21b4e38de082284c648e68d1682e21053822201744089c849546df2369c6e7c1a5423e4249c20a210534227218f519be06e1484e8bae838ea1c790daa06d6070f01b8421022b3e0c0418f21ffe0a36051b81f381d4e8f36428b015150e0891140e0d04b40a0b109c23c705162299040045d7a13150984842802150128c101c91560344215810d12055422af05b107ff02d983ef442b90bbc86b1434106c68343034b823e411f10d6286820d2b06a3434486b482ec218f50c78862c03171097821501288116e10460bec2f3a0bb0909c031ea18f10c580bce431182f980cd284ca439a2369c6efc355d0d081a82212a063d484c063c883da1b810daa06e4022e88ef82b48af7823e8235c8df42bf8154e15820ce217220ffc0ffe08dd044847f7446cd0d00445e19be18f60978271e0ad40dbf488f86e18200a3ff80fec111a02ec2373c0dd80df606ff81c501c5c0e3f039a0404422f88dbf437021b850dc486d4036a81b581b5c07030372038381cbc0475484a818f50c78918008c5224980a8a88bf0338019a5149e8c5703120bce82ec212550a640669431182f390c0406010230016202d4412500cf20545433806698200a1139113c844204930110c082a0416021d011d51b8e86e4436a01b541bfc0703039401c180e5a0545484a916582ec22ffc55b417610ad4063d431e219c00cd28c4f4527a315c19de05f1027ea25dc142c13c60d92177a080086b1435a21a080d120681035182039085004b0098b07fe07ff011f4226c07f607f7244e0089c889e4248044f91b4e0e3f084e10c388728401839a21cd91b4e06d5088810e886df2443888b415a822428490024881248089c8dbe46dfa1b851b4e06d4036b01cd00e340e0e038f040440baa85d642a2a19c483a442ed1b4e44660da806d6038d01c780b9017561b4e42ea0e68101102d8910d86df21b811b4e06d5071f81bc487d41c8484e419c42eac41b4808c23b90dc886d521450545424aa1490829c11e10d028685434101a180d7c0d2e02c82170423e415a80994863d44a78c4f884e013252058132a21261c761b7c86e046d381b541c7e06f102ec21325099484b902550bce822a847484278233c473c36f81bbe103009950dc6216f0da71b8d05d842b5011f40ba204440227236f91b7e86e146d381b500dac0e1f038901ca40e68071a070701c780ad2101102eb22bdd0afa85d542db018080b9086620338818c90a6015160802889e420a8105808ea84ca4372a1b58379410051b7c0dc6044f2105423ac1ff8216484ec027707a383ff03ffc0eb884ed1d3d040045d7a15810ac286080215010a083941a0869fc15d10ac08d6f434206b2837001c74823411390bac86e1436b071e82ec218340c242f3a0be22f3a211c17620cd28623179d10830bb104b2107d06d50dc9066d02f88c4f836b01bc8264c4220179c8601062b819650cda19a60bb085f103118196519de19a60c200c17179d089e441704018567a2b390be40602179d0439113d0da70e13089e420a88ef839921b5438ec1b5470f416d82e4410a0407420390bbc8688434486c9826609a686d3873484b3880e83948110c633c17610c3a061e18ef056a06df01c64113c84890b910bae431ea18f119be06790cd304a1134f06d50de306b8434106b18344080e82aa81b25101c86890d11073402e90669872f236b80dc40927089d047847ff83a980eb011f21c7e8da706df01139124e175a0a9a0554207d0da7039a066982bc22b582bcc11e1175e9038023e21fb81fcc177a175e8f8f03e605de8222044e82ec218440c182f3a15fc158a205a100608028dbe020b089e8200a17611c7e0416025502279179c86e24301836b81cbc18f21b4e36fa0874227a0800847843ff03e581f6c07f10407211f10d0a86861a5d047847ff01f180fd811f20ffc0ffe080381fd81fdc87f807c701fb419ee067d0cd307fe033e019f80d0007fd07cb81fc80ff419a6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15452 19547 == neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15452 19547 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.sepC 20 (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 29, 57] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩, ⟨(m.upC 25 1 [29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 57] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 46] (by decide)), ⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [40, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 35] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 41] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), ⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [56, 52] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 57] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 31 0 0 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 3 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 43 0 0 (by decide))⟩, ⟨(m.bitC 43 0 3 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 0 (by decide))⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩, ⟨(m.bitC 3 1 1 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩, ⟨(m.bitC 6 1 2 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩, ⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 14 1 4 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 18 1 2 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 22 1 3 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 3 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 45 1 2 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 49 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), (m.bitC 49 1 2 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 54 1 2 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.bitC 62 1 2 (by decide)), (m.bitC 62 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 4 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩, ⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩, ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 26 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩, ⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 133, 155, 159, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b60 b66 b77 b79 b96 b107 b124 b125
