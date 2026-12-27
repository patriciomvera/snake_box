import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))) (.fork (leaf 13087334531) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))) (.fork (leaf 24740957888517) (.fork (leaf 81000833945388945089052676) (leaf 95118293049477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 119690002524450360552145028)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 25840603750407) (leaf 43433863667727)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 31337759301653)))) (.fork (.fork (leaf 18143619768329) (.fork (leaf 31337759301641) (leaf 18143619751945))) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824393) (.fork (leaf 97318121808009) (leaf 128104984289445)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 1466419) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992909299906)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 44535120437257) (.fork (leaf 57729259970569) (leaf 48933703852041)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421)))))) (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 52232238784527) (leaf 61028197556295)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644899552838074382) (leaf 131405666967751)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (leaf 131405532717255) (.fork (leaf 122609439694991) (leaf 139639713752531290929283214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843418185)))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470487) (leaf 65426781003847))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493337))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15369789603) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4276487)) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4342047) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4325717) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4473253) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4489693) (.fork (leaf 4522463) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 1138747))) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 117657408552976)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1204331))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 10939990040) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 15771828248) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1532067) (leaf 13422362659)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794211)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 11677884462) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13690830915)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 942147))) (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698512460))) (.fork (leaf 13691150412) (.fork (leaf 14698594390) (leaf 123159664394326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732)))))) (.fork (.fork (.fork (.fork (leaf 38521847846) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39730249820) (leaf 39864483934)))) (.fork (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 5046837))) (.fork (leaf 5128759) (.fork (leaf 5128809) (leaf 42149421623))))) (.fork (.fork (.fork (leaf 5210739) (leaf 42820592185)) (.fork (leaf 5227125) (.fork (leaf 42954826297) (leaf 5292669)))) (.fork (.fork (leaf 43491762747) (.fork (leaf 5309055) (leaf 43625996859))) (.fork (leaf 5325441) (.fork (leaf 5374599) (leaf 44162933309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5390985) (leaf 44297167421)) (.fork (leaf 5407371) (.fork (leaf 44431401533) (leaf 44834103871)))) (.fork (.fork (leaf 5472915) (.fork (leaf 44968337983) (leaf 5489301))) (.fork (leaf 45102572095) (.fork (leaf 5505687) (leaf 5554845))))) (.fork (.fork (.fork (leaf 5571231) (leaf 5587617)) (.fork (leaf 5636775) (.fork (leaf 5653161) (leaf 5669547)))) (.fork (.fork (leaf 46981849669) (.fork (leaf 5735091) (leaf 47116083781))) (.fork (leaf 5751477) (.fork (leaf 47250317893) (leaf 47787254343)))))) (.fork (.fork (.fork (.fork (leaf 5833407) (leaf 47921488455)) (.fork (leaf 5849793) (.fork (leaf 5915337) (leaf 5931723)))) (.fork (.fork (leaf 5997267) (.fork (leaf 6013653) (leaf 6079197))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6243057) (leaf 51277341265)) (.fork (leaf 6259443) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 6423303) (.fork (leaf 6505233) (leaf 6431319))) (.fork (leaf 6513241) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1d740a5f47ff213840eb40764076583abc1ffe0ec643a481d880eb20eca03a403b1c1d760ffe6b14215781d5c569403af1580d9c361a9945fd017e81b2e8d9a5f70019e019ee06b806d5835b80dc218b5075f01d9919dc569b42c11430916be1d620eb0849c28c9a1d6116be5128672cb87e823501d781ffcd603670d817d835328bfa02fd02fbc1b2e86cc46cd21b390cf0067a067b819f80d14069006b301b000db20dc703430349c0d8a0d9606db834780dc20cfb08fc062d423780ebe03b3233b8acd40b4f020024a1c23cc297d0a140531053382868142e0b4f075ba1d71ac72d656453d029f8150c10934b2d037f91bae07342b063e6e87ff3464dac9a88be045d959110c300b06022255378200211e570888451044f81031090088860557563582002235c117c1a87420621530087c056660ac8166018ae164a0ec28b57276e1578a861419491ffcc1570493a32ad18f40b7b12baa2c68162e0b1b02b32186465f4100108f2d60e440b811240894076e0403820381dbed6036b0c83b3916bc469aa261097e2b09219e01b2e263003bca16ba89b41a080d1455cc42d150fb875f1582075fc173986a4d47a44bbc35b83af144d4abb2c7542aea076683a483abc0eb2076407ff83b190ec40eae2af401d20abd2855e270d81d9919dc0ecb2a5323aec1d7c0b4f03ac32fc41456513742c11312617643b2ea82c16880e905527452fa3ff919cf57860b0510d2191e075e270d83af80ec80ebf475795752aec55542aab43ffcaaa055562ab30781852fa287c0ec40ec703ac8ad3d12fc0748ab97043470890ecb075d83af814be8ffe687721688aa54d57742fc940681b2e8d9a46cda1b390cf00cf7067d019f80d1406a603570371c1a3c06e10352833ec23f0257d2ad3956a170d4ce1f45ab155d83b0d568aad3555a119043add9c3ecc4b442dd59c85131387d16ac559c43b0a216e816c1d7814be8ffe6a95355dd0bf20d9746cd2366d0cf00cf7067d034ac0d3c06a603570371c1a3c0d3a037081a9423f02b4f45ab140684afa076143ae355a01d6ed53023cb218600c3255424298155ca29e498c2a95555d0aad629da14be8530052fa19491ffcb8ca4294032ad0c4afbce14be8a3f0a0ad542852fa1149031555900ec95576194c8fff065703aac1ddc0f5a2aab07c9aaaca1d481dce07a9aa5d0fff289822d7876341d6116bc0ebe2aa3144c11ecf54e2774e55282a9c9551caa90552b475f144ca87ac10e477dc10e43c1411e909040e9645af5130823ca297d0ca48a76451f028fc09008cab42df48a3821c8f0683e3552e85cda2ead0d98867a069781a8012dc26de150e54b8201b0fff03ba144d07c3c3ffe770c297d143f541208723b3eaa44855e07578ad3d1d97529a0b9c8ca647ff81d681d7ed50d45d7818800c420cae065781de00f9287cc4603028a819dc05ae064f344c18d3239ea0ec40eaf075f01d900ecc8a2a2898a16b95a7c3afa87ac297d1ffc8c8f06739386c7fd83dfd15a7b53e80f79529a1d960ebe287722d580ec28ebb235691a486ce43e03634bb19e80db88dba46dda19e00cf40cf706a3035681b2e0dbf06e501b901abc0d7a27c401d710a2254da233ca52e6a6a43ff91ffe386a486ab11fca96c161208f48a5f4653319e51bae0dfe038e01cc40e84100d2a5e03ad914ac0545428e1529414ec8eb74523014880cb2890643328123829543ffc21aac47f2a5a058483a1344047434305c856af04e14be8652465323ff9182e061a4613042e919569274032d028fc0cb298522cc954941d7f04520314019310db88dba46df219e00cf4067e06a3035381a3404ee44efa11c14afa845e7d9b4e1b075f03aec0eb4074803b201d8881b80a5f47ff35200854c8a862a42213809c4645d612fc5480215321506861c16881d740a5f47ff21384a8e63afe08028dd6039a0f9b9103c908204bb4349a70d83b1c1d5c074802002297d1ffc875a075f01d9919dc0b5705af81d611d76076168ab22c1c160c3bf16a2ca21980a1c3e711e4f0fc9de9e4297d1454519028c9a1358a36a8a6e0537814c414ce0a17050d01d711d6ed3cb442d846f10862085e02b10158408dc08da0677a19e519ec8cfb433c019e819ee067e068381a401a56069e0360036ac0db206860693834bc0d4006c50369034780dc206ce023ca2e6d0ca48ffe6a00a23d810fc540a05d5a17680c12061a426921345183c0c2604d781778195689274593a19680b780b670ce902e5d1cbe873143740375c4426853c7cdd0b9b47ff22e780c2204aa235f2267982ae89ae7ce7047945cda1949194c8ffe422201201120e53db429f14fa04e180b2760ac82d9c1956866508152309812dc85ec030d22ced181c05bca5470b9b432923ff9a7c08b9e03088315d194f1afa1736865244b702ead205547e208f48ca65f372375c1bfc074207478241914ae05c51023019650cca064003382307a35f4100108f28652697c14e991b2e86cc46cd21b390cf0067a067b819f81a0e068a0348034ac0d3c0d6603430349c1a5e06a00362836581b6e0d1e0370833eca4d4040c5f2ea11440aac1a8744b7023da936c11e51ffcd358445f0235c1176536329c88120121a48d1b42a6019e07c748d66036009fd8159c861a42cc0e14c85d4100117368ca647ff34da008188cef433ca33d90cf0067a067b81a400d3c0d66036001a181a5e06a006e583478088852bb694e02918159c8a9705d5a42e88d7c861a44db219940c72099b032ca33590912874042de02d9de43c1530a4468678067f0359a949c36ad0dac8dae433c019e819ee0cef0342834b80d820d17a4990479699e8e111113e532d441f14d3d091c51be0901047a4e21a16e40b7009064bd5837ed1bfc870043740375c0ddc0e36073d01cd01d0e054548414360820021a291a2e868c433c033dc19f40cef069f836b81ad4532e020622ab836fb475e0a99482e0800889f02288103121a48cef433ca33d9091c0678033d033dc1a0e0d2b034f035981b560dc7069381b141a3c06e1043f02e6d0ca48ffe5e5782ead0bb40a97030482b390c3484d24268a2a9c183c0c2602ef026bc19568927432d032f90b7819d205b382e5d37648e5f44bb01ba05472f78a08f28b9b432923ff90a78053e2947233bd0cf28cf6467da19e00cf40cf7033f0341c0d140690069581a781acc06c006d58371c0d0c0d27069781a800d8a0d9606db8372c1a3c06e10367149a8a5763844444f81144795e0480443f02ead0bb40609030d2134909a28c1e061301778135e0cab4493a1968197c85bc0ce902d9c790e884e08f28b9b465323ff911ae08bb024021110a5380ace454b82ead217446be430d226d90cca063906070266c19ac848942de02d9c172e8e5f439821ba00dd4074003a29c6f85cda2af80aac059804b702ead0b24ba3d02ef101785cda1530087c0ace5eac082e820021949a4bc8d974366236690cf0067a067b8341c0d140690069581a781acc06860693834bc0d4006c506cb036dc1a3c06e12935010317cba845102ab0e111350e896e045d810f882b2044431d704004201022f8155c384445672f229795e0b1a044302ce982ae31eaa47c8dab436b236b90cf0067a067b81a141a5c0d3f036201b280d820d17035a14931117c1b7da36d040045cda10310a9804510c002e1110aac0598045d903181756859242223d498200211e517368fff28fb810310a98045129058e11111765223433c033f81acc06c006c782b390aac059805d5a16497b9a84a80314816d9121e20ba08f28ffe43428346c08880480421f14844159c8d67433d033fc0d22082e60ac812a04bc690ba4afd059802cc90ba182b2bdcb5d12869285cda19491ffc868a468b21a310cf0067a067d036fc1b3e0d6a056721558175684a80304818697bfc2efe0c5232ae08028479423d220f8117c0aae28eba123811ec1f454e21a13080b7209064f95a37ed0dfc8dfe4380220bc0dd006ea06eb81bb80e480744037c01c580e680e87023410cf4284c11e51ffcd1be02402227c7088868a468b21a310cf0067a067d034fc0d8806ca0348835a8704c8ace458b02a5c091290ba030d2266cc0e4346d0d1c8678033d01a281acc06c506cb0f229c22410019b823ddf28d513b30793c3d8f1ea9145b1081888be9a8111bc42188217819de8679467b219f10cf0067a067b833e80d1406ae0360034bc0d400d5606e5834780dc206a508fc062d68c8c3ad970d536fe7b9211e6125c0a7a053f02a182126ce500b2d037ed0dfc8dfe46ffa1c011d6c86e803750375c1bb406ee038401c581bac0734074384208a2c04dc11eef945b110b611bc5f3711b2419de875c475ba19e1cc5410019d983c9e1ec78f548081888be05570f675159c8678054bbd50852fa1739142e0a1a03ae23add7c8a3e6e61a931b2a34154538a2968541054313940351c0eb667663e64852fa21980a1d0e420ecc8cee05ab82d7c0eb087614515144ec9d981aa746b321ad10cf00cf706cb836fe7e6c46f1351c90e604e34dce84bf50d88587512882d750f583c022d7a87ac2d783ac53bd41d960fff287e1449d0a2c0e9b076d1446c3d5428aa86143ffca2428756077783d6ca2361f221ffe511943aa03bac1eae0f8f5d3c10dea887d4420314e074928858ad3d1d5e510e284b10cc10a853f321bad441e0ed80f0f03d2d0f587ff81d28a1f63a9a137f44160e420734a1e90fff075781d24a1f63b1a1bae0dda039a083957d88df4a161cad3e0eb2075e03a403ab81d940ec703b150ee9f6213f1115ae8540200fa2a7dc2943aeca0802d702873211a81d7e897e2860d08ba871215040938508d1dfd50dd075fb43788d481d829dc61d821d7ed0d942a110de286bd423e84acfb82861c19490a143ee0428a0fb85144c436a616583bd94c60862806cba36690cf00cf7036e0371c0dc2064a5f6f20b183b3233ba7c043b280ec40ebb284b81d81a15e0ebb285c22c3a846c2c38a16ac37c744f3a77285913eb83b350df50bec4fc67e850a5f47ff214280a820a2a051301444a1328f5707afa3cad1e6e8ce702929426d14d404981c65098c00b50f0ea0b504fe27d830ec7281550358587c69c82a0d08d9fa12375c74940721039a0e89e7e3c40359dd8e9de150c40aea0370a5f6829214280a6c0a1a050b8287ca0d6507b47ad81f141e4c8f9744e3033b8a0df3b6a194cd072432c140ac1f1c8798479fa33b88d82ea861d76076646774f9485430424d1bfcba4270fb040143d301ed00f6c040e1f7881e411e5c8f3a47b7a295809700cee060313bd99da6cf8a46fda37f9093406e806eb8660d1cf404f10ca30ebe076503aeca0540ec703b10629ca07a854105430424d1bf68dfe43740375c0e100dd6039a421d852fa3ff919cf3f0a70d45035276d23ad9201ac36a43a1217d9f424297d1ffc8a2a028881d9919ce437d680d075c9eaf2227cd99427183c94e89d1b9e8dd643740375c1cbe074205871406ca03e100d7e85047a4653216c40b651a7a0a88ed6aa03085a80ecd0400423ca297d0ecca63046cba36691b3686ce433c033dc19f4067e034501a400d5c06c0036e034780dc20d7f067d847e09fda845e045f822e8081885880240211387abc882627fa84ea853b4297d0ca485300527027dc44f08cab465b864a8200211e514be84724238210440818842127f1a14988b5c74e908f28a5f4329298c11b2e86cc46cd219e00cf40cf7034501ab80db80d56068f01b8414ec9040051d832ad4c5c12021b5cfbca74943f4246eb81c840e683ec47ddf3a4a06ebce1d8200b3ee42e74297d0ce20a6f0c5aa1b8519ee0cf606cd13ed83b341c280e4207347db50764076593e589f4e846a27d493eb05ae00ebe05154f5382a082a189f24424e23780b4f79314f9e42af12fc4854cbee0075f13c990b044c4965130a2a27cca2a1809384f8f21270ebe075fa2c3a7bd46cd435333e4e161d3e0214553e321d7c0ebf677ab87d877f21df89dcee1f65ae00ebe9f0104c5619f4ef68200222fc81688451022901031139404217da3074927bd2127097e28eba03a44f74a77eae1a91d7407482793211aa7a8c297d9ea6892e054313bf12126bb5a476381d640ebc0eae038033b811bae06ee042d93ba40e68073e074383afd9ca01082032822d3c9d9c0eb65bf013b301d6ecdd403ae21495f7553bf570d48ec703ac81d781d5c4f2742af13d2477e33cd6700c108205a79086535328d9746cd21b390cf00cf7033f01a281a3c0cfb08fc046f098b84c4b03ae30d8475bc1d811ffcc6b142fd06a651b2e8d9a433c033dc0d700dab06b701b84316b3966816a3afe97e2074903ac21d640ebc4edb075fa15789e2e87491df8a1d61700c42030841431283a483ff99db0beed1c3521d611d8e20c9218b30bd00bec05fa0d4ca7c401b2e8d9a433c033dc0d700dab06b701b84316a4e5903b030c36199c1d2676c411e90a820937024d01d241d5ee20221273b620e920ca647ff93bad19dc0ceb033a03d580cb2ba420e852b4f475dcee8a1bacee4a772a424d748437fa161c1ef6744f0b0f23428758821c878183802e1f50ddc0e8774c1054186e90a2b74294e25476501d640ebc0a5f47ff213841d740ebe03ad13b28745c3afe0b9cbf00194d0a5f4537bc9882af139141d8e0748075713a8510b64e9e47ff217d817f41a9946cba36690d9c8678067b819f81b8e06e1067d862d4237807585831ae1f460c24e5018cf0c07475ce847846eb8e1dc984a0719039701cc41d6ece772189076084bf139409d3a4c58854d0ffe42fb017e835328d9746cd21b390cf00cf7033f01a280d700dab06e3834781adc06e1067d862d49cc4b8cf46eb837f80e32071c039701cc40e8440ac67378c678603a04784477ae954984a0eb75c3f219490adc3ede14eb032ad652886650463c3fe86532832510d40dcf4374a376d7d6606e8037501bb80e100e7a07074e4f83ac247e098b20eb6662e1312c0eb88eb76729215249ca80ada1d120505672343ff9184f391a0ec0858686c304d69c310e6a0328219457d000545466d829790cb2866059e53a1f1ffd0ffe42c102c1c160c40ac46eb81cd09c5007480763938a4854c85f60d4ca365d0d988678033d01b001b1e06c506cb0e374860c306343b03080c9a001d62719f0ffe0ac80ac703a442a683ad138883b3425fa70d538800ebd387a1d7ce8ba0eccce1b1d7f0721039a3eef82af4c1ba07181d991ffe4dd144970151014f40ec6452fa3ff909381093424d01bf91bfc86ea06eb81c580e240734218ca420810b64c2b075703b1c1d94074803ac21d71169e0a171e4c137c40ec2cdc11ec786a64353c8b060270cdf085abc373852fa22fc9b823d781ec79342008e4868a468b2345d0cf0067a067b8346c1a5c0d46035501b100d9406d406df835380dc80d5e26a5829d99aa0cd529b910a5f450b828683ca4ad3d19dc0748076383b281d5c0a5f47ff213866dfc2e6d3b8689ca1c2b22e78152e1833096d43f5444fb8b7852fa2e6d0ca48ffe6675a1608160c0b071df8b33b40eb08b4f26baa216c0ac811bc442f10c65854c8cef433ca33d90cf88cfb46eb82d5c0cf0067a067b833e80cfc071c03b0a1a280d4c06ae06d5834bc1aac06c506cb01b481b540d1e037081a940d9c11f80c5a935f00eb8a57d04b58295898440545475ba147014340452053b2e16c09dc8bab4315032ad0cd2f9ce14be8a17045f9352c08e08a765c4a4d50852fb340116ae07616684134d5142e08bf1ec48f77c79303d8f26a0011c90d148d16468ba19e00cf40cf7068d834b81a8c06aa036201b280da80dbf06a701b901abc4d4b053b335411394c11e0274bf1b8329213f970ac8c76233e8cab852fa2e6d0ca48fff0293029380b820cab64d402ead0aac812a14be91f8424c024bc7aa24d244347243490cf406c506cb3c8a852fa1d7114ac4c22075ba286808a43d891e4c0f63c9a484d20428e1311d0a8a908254ac0e3688fc2f5441a3c8cf722bf0a5f45cda19497de008e65f4581a291a2c8a76433c019e81a8c06c406a7095f470b604ee45d5a18a80aac0cab45672333c0cd515e214be85f60d4caf625142e0a1a03ae30d6475bc297d854cbf425eaaae0180bec1a9946eb8397d8866073e037401d850ca0865143a00f6256fc00a170eb90b5f200ab8cf8200211e508f48a5f465323ff998b24cb403ac22d7c0b1438cf635990a991bae076142fb02fbc35328dfe039881d088158cc2f0366236690ca08651433d033dc0c680d2f06ab01b141a3c4c4803ae330c48d6e8524052d829680cb289065cfd2316c120e05bc075ba1201142c046004ffa2ced084c12da08d44c8745ab81d85995ccc5523790a5f665306a9d7b1e8a17050d01d7198443ade14be8ca642fb06a651b2e8d9a5ec4a19e019ee0a6f050b828681b5606e103ae23add09700a56260e3311d743c0dd70523038680e200742074781965099409bb433746c8a153217d835328d9746cd21b390cf00cf7033f01a281b560d1e0370833ec23f018b508de1312c1d6ecc6b02c5131700eb88a56260e3311d1bae052285bd0ca6662e01d7114ac4c1c6623b0d851bae0a46029101d081d1e3a3a432ca17223644297d142e4c007abd05a205a781d618d66ca2619de8cf6467da19e019ee067e06d581b840d9c18b58ec30a5f450d397e82cb4434852b4c388200a151573ec8e36438e21ba01bae0dcf0388838ac8632cc1c0273010647c62e5f216be4c2f1f5981941419206401c5fb8699a750161a16f439e90dd00dcf1064c0c08200b3070097004e602832213ccc1c100570d28466413b4359425c02958743c10824ce5c350825c4352852fa3ff9191e0ce705fb81d641d940ec7260781d881ffe4bf31d8d0a5f450f816a41d5c07482601011e514becbfa424c024bc1d74469209010a5f429c4bfe823921144eedc297d1ffc84e1075fa3ae87fd83dfd075701d208d2411bc8d2f0ebf65f8212703ac43aec14be8ffe427081d610e920eaf240e83b2c0e900eba075703af897ba0b4e028a01d680ec84bd08ee70ffe458302c1c903c85a205ad816b00ec8076043ad01d8591104bcf4543c67785cdb26f90ac405612577a2e780bb40c4e028a0297d97540eb7450d8ddb57bfa3672036e236e93ed20678033d01aa80da80dbf06a701b040d904bb204a7a5b6852fa19490c704b9424d4126b81956c3a073070400452fa273c9716075c428607eb90c703dfd1b3901b713ed206780697035180d5406d406df82728972849a81190a0ab82002297d1ffc85251efc30378181e39834209147e82002100508f48a5f42e721949194c8ffe65878f80d0c908a6e0298828780c680c6b23cda14f00a7c09c61c35320540c124b1f432d016e01956a5a845cba36fd0dc086e14251010480b7805c5033c019e819ee3983436001b1419ec083e0210020fc08420b37621c9226d120e270c0483237ed0dfc8dfe437401ba81bae06fa03840389c1bd60dd6039a0fa4c131c84f64224020790bb287d045ef832fc1f3687d243ea21f591ff607d843fe03edd1fee0fbe43fd03f1d1fde0fcf43fb01fa91fd447d147f383f7d0fe20fe643f701fd11fae0feb43f483fb90fcc07f903f103e990fbc0b178fbd040142e7312d51bae0dd60715038b80e68073a02eca18c812ee0509447381198592c13da14be8ffe436e236e91b768678033d033dc1b7e06e406d711e6d0a78053e1c35320547bf08c16051f91ea9197c874043a123a1d16ce06e806eb81bb8172e86fa03808375a4064100114be8b9b47ff32b1d19de8679467daf7f50cf0067a033f01428143c050c050d836ac0db806d2036701d711d6e8bab63cda2f3c18dc053c029f0e1a90c9090ba0623818698d7c8bdb46070199408424a1b440fb983852fa19491ffc851424d7b27a514dc05310533814301436479b43ae23add0a78053e04e392054952e8ca7032d01894182c4aa9032421b711b768678067b8365df05c2e6d0c680c6e225aa2ead1bae0d9746eb037dc0cf006dc06e3925118f548b6703a023a1d901e2e5e173686524a0a896b4173686526543032ad0cca4a8705d5b228d0b780b9742dc816e249e42f3e50d4100108028479423d22e6d0b9c8ca647ff236fd0dc086e146e3219e00cf40cf7033f01a400d3c06c006d581b700da40d9a068f818690c908bab46070311c179e0bdb44af010840818881f02080104408244a1b44cf21710135c0b9745b3816e40b208489024021238120c8dfb437f237f90dd006ea06eb8379c0e10071606eb01cd00882081e42eca3e6908cc04ac07d5a14251f3e898e47d7219b00bc407d847d521f451f6e87fe07dfa3fe80fc887fc07e7a3fdc0fd487fa03f623fbc8f6e87f607f323fa80fe88fe707f5a1fc81fdc8fde03fc23f5c1fec07e907d3a3f38165c0fc68f8913c5940d040047ff2199493de867806d581b700c34864846070311c278a4a06440f81031107e04211f39a40a99148369a08f485ce64fd824190b8a204142dc0f9480cc885d954ac07448200a16e41156199c040f2119812ec0476437d21ba01c560e763113047942e72346c77bc85bc02df49c18200211e5173685ce432923ff96ce43e03506f81b711b748678033d0365c0da20dbf036082ead21740bcf06370186917b6842104b3810310eb88411020909fd84b6c0cab5def23add0cca467342df016f00a78053e02402241c7cab24f20a2849a31efe8f80d0db88dba436f219e00cf40cfa06cb81b441b3e0d6a24d30e1aa33bc297d1ffe08a7025482c9d8d5c277e0ca48ca78cfb3e1702002f8785cdc297d14dc05310533814301436075c475bb1e6d0a78053e1c352271c9328481592d1047947ff233bd0cf28cfb433c019e80cfc0d0e06b301b001b3c06dc034401b140da40dcb0367125d9152e0c4e030482efd159c8648425402cbc163e980d4243045485cda2ead21740c6e02ab02f6d8d7c86484567212d019ac858c02df0118859d419491ffcc91a45b382e3c0b7205b8249e2199492b086dc46dd219e00cf40dbf03722049820023ff992908a970627018247c9e8648455702cbc08188b1f42540361927ce8cfa0da1065264a2032ad282b249a17368ffe431283058197c864846e3a31b88b2c11e9194c865943a021d050e848e87437401ba81bae06ee037d0389c0e700704038901c00120c8464024b28105088c7ed608008b9b46dfa1b810dc28678033d033dc1acc06d206cd0f8705d5c1005173685ce432923299172e85bc02e20171491bc8dfb437f237f90e0086e803750375c0ddc06fa071381c780e8806f2038b039dc1bac073407439202c0cb28476432d0618c08cc05d9440f22f3c103e0957027b2311c91ca06484635832ad1b7e86e1433c033dc1acc0d9e06cd0f85c5d5c1b711b768678067b836fc3a608dae7bf1047a465322419120e48d0432d019650e80874243740375c0df4070106eb47e7832923ff9919286dc433c036fc1b94faf21736865247ff322e5173c0a970627018249136864852d4231ac0b340cab456729ae52c3c100108f28b9b4a0a8ef790cf00d66245182ead18dc0556032422b390b18054c059b31b4c081886c6424026df519ee1a860ca486cc46cd219e819ee0dcb037084974655c100108f2865247ff22a5c189c06090324296a118d604a80655ad5290818a58744d782218108e207709010a5f45cda329910b604740475023ac4192ba7b46e7a1ba51bae06e80375037f80e0a073103a101d181c4e0716073b8403490a4850c050d81d711d6ec79b429e014f8130c04c2027b21425188e0634032421b711b7486de433c019e819f40cef06cb836fc1b3e0d6a23d4af85c0cac0bab45e786448200211e508f48a5f45cda1949194c8fff1efe8f80d41be06dc46dd236ed0dbc8678033d033dc19f40d0f036201b281b2e06d106df8367c1abc0d6a1f0b8f82017568b974637015580b7205b80567224190cb2854c02470f8390cca040c42402223c195685c1075b21480167684614b210764886b058203a403b2c0ec8443542d60161885f21d821cbe873143740375c1b9e0df78fef06e8037701c040e011f9e08f485ce44558239c8872890644bb037ed0a1286e803222379c0e4805d604570239c8872844102a90f76cc32c11e91cbe8730437401ba81bf60e07038111f9c8fd20906423201259088c823a080285b98fc50401423d21714171e090644558246d0880208508ed07ce43eca3ed81f748faf03f023eac1f948f9a43f4220dc1fac8fdb0fa3040147ed01fb01fac07d143f4020dc1f940f9a43f003ead1f7407da1f5f0f9e43ee23eec0fc287da07e5a3ebc0fd08f9b47eb210a81fb687f10fa5040143f803f7c1fb607d247eb010a80fd00f9b47e583ebd0fc20fba0fb5187e1ffd0652465323ff90cb286650655a30580c4a1859625aa1b910c68067a06dd064883ac212708cee85a221c242dfa3b011d500e90076663c3212701d7e8ffe45fb81d641d94478963b18efb876382d388ef01d621ffc8ec723bfa3c680f128bf71035c677875fa3ff917ee0eca03af11ddd0b520eae8a57477561c2c67783ac31d881ffca8cb6109a216c0b5807614d53a35990d68a6f2433c033dc1b2e0dbf06d71084461d416a5d19c168a21ac6a65f79519e51bae0dfe070d01c400e38073103a10424c8ea80ec707654752852fb002c7ff411e508f48ca663802147014ee052102910291809940906432ca12380b8c06652391a1d640ebc0eae03a401d99757e04806377a297d143e11f8058701001866e8b9742d102d5816ce0761444f8eb7d4c608d974367219e00cfc068a0348033ec08e0a278353f07592384a3ab80e90075e03b32297d143e47175318236694c450da614be8ffe475b212e01376c32321950307823f0061c453b236ad0a5486781ab546ef0793a3c1d7cd284b8022282d7808c80439304f047a42a2b19fd0a480a56052b81968120c890702dd03ad90ebc0eae03a401d640eccc6ee23658758852fa287c75f8865247ff217e44c60941506cba1b311b34b8ca433c019e819ee0b0e06d5834bc0d400dcb037082e5d186e8cab42de02668857a335a0ca4868e468fa19e80cfc06c506e30833c59b5110e240c18b9ec3cdf4932cc19491ffc86650320032ad0ce08c16745f0dd7039882c3a19bc19491ffc8cef467b219e019ee0dab7c130dfe038e01d08865af9ca719ec366870d0ebf43ac22d3defe428ec2db447e10b4c0d1b433c01b700c988c974635831b90dcc3aec8d428a8675ef469f1d5ebae88543baf782e5215102e4d0ddc8d06eba208723b3a0dd00dcf744f0400423caf5b411cc935c08e50b9b468da34790cf00cf706d581b701b340c9743262313844e03e9e1757049c1d2e380b85433aeb8200af8f48170207a194cab438cf30b9b47ff22e78f8241609de5c3758744f0ae60abc45ce433281d640ebc0fff076321d900e900ebe052fa32991ffc8eae03b101d68854cc52a22f521608160e3bf1629581d610b5807614635918f50a14053102860286c0eb88eb7625b2375c0e38073103a1040340cb285b8052302e5d0a8a85bc052b03ad9184c0cd646e5219e01b5606dc030d21921181c0c4788c90400432923ff97bfa3e035b3901b711b7486de433c019e819f406c406cb81b441b7e0d9f06b5117d48c0a856202b0814508c28100d230b2375c1bfc073103a31113d185e066812f8a2ced189c0bbf4210012a020642e6d0e15183a1736874043a121ba01bae0708039a0f89c4b4625f105d5a3ad917b68bcf04af4453820022e6d7c2e25f105d5a1450179e055609f922b3912bc054c0206212d01d6cc5f088a7085b04758f85c4be23a7b46eb837f80e62074203a304036227d07d08bce45770eb10a5f465323ff90b5807615d6fa14280a180a1b03ae23add896c8dd7038e01d08201a06595530a291810b605454d53a29584de48c261d6d076403af019498a760cab46dfa1b810dc286e2433c019e819ee0cfa069581a781acc0d9e06d581b700d1006c506cb01b4819ec0d9a069d81d641d5c0fff07632100108f48a5f45cda3ff91ffe076203a401d681d7c42a66295115d9181c0c17030482ead8aee075842d601d853f5c3e034637015580eb8850a050d819211d6e8c47225b2375c1bfc071c03a10403488c8852c02a2a1488120c848e22be2216c54c28b0606178170417b68b3b4210846287ff8f75c159c85c102c60b36a2b58a5f852fa3ff91874861a42c10efc5183c456a03b0a16b00eb08a1f7d1904004200a11e914be85960fd7113d97c06875c42890299c143c0a1b075bb12d91bae0dfe070301cc40e840e8f0806914f50bb43e17462702a5c177e885b032421288095006342174a103188ec44b54384220f8120c85b80374110e430be8440219314150264bea7852fa3ff90cb40c16051f8ad3d0ec40759075701d20854cc52b03ac216b00ec285148a4f3e8d14bf0b5b02d5113d83b0c297d0e90075a075f10a9989ec8b5b2278a40350c4a074043a121ba01bae0708039a114443f5c3e0343ae2286c896c3ade0b9c8ffe436e236e91b7686de433c019e819ee0cfa06778365c1b3e06e406d7035a8856a061a624e242e90bb43e17454b82efd0bb2885b02511173852fa1d61143e3dfd08de3c6887ff22d6c0c4a44ab6266a1b711b748dbb436f27edd0cf0067a067b833e80b040cef06cb8367c0dc80dae06b501869217485da1f0ba2a5c177e885b025110ba50e10870a43740375c0e80073130b3047a452fa32993f5c3e03432421d7114360634075bb12d91bae0dfe038e01d080cb2852c02a2a1488120c848e1667a160a25ace9ee239432991ffc873103a103a3c310e0659430d217100a5899e214be8ffe475b3123c54c2858205839122d1bae449c0fd70f80d0eb88a1b22390eb7836e236e90cf0067a034e01a101a7c06e40264832f9794204d145b5087e842d9031089168dd774f70ca6439881d081d1e1859432ca1b910b880a5b030b447a821c82d79c9ac19491ffc8c271c0a110fc655c19e80ce08dba031a064886532295c0b8a204641ad05ce46eb037dc0e140e2e039a0611d88b6c2ba4233025d817bc117349f60476823d232991bfc074203a3019654c200a461676890682e7237580e1407340c23b0ae90bb28976208b05ce43850fa0d208ae24e0ca48ca647ff2e0500c348cab4304819947c103de9432ca149102343ff917ee443c45af0ebf852fa31ac0a510cba887484391d7f43311d7f0401423d222b811564ea286303ffa1d5d10b21cbe873143740375c1ccc0740039f3933a1fa2375c0e6207422204a39e90dd00dcf2207a3afd0e900eca03af03b1c35328d9746cd219e019ee06b806b702bb815b4058602e101d815ad20b9645b3b8cb83a403aec1d5e075e215330e2075fc3abc1d7e875e03a410ff10bec1082473521bb81bb70e2a169e1d6208f4c32f120d06504328a31fc1d760ca6432ca1980cc250f44367437581bee0734039f01739874285f60328219450c820c860623817650c5c075e076503b1c0802847a452fb0f3d0898089a03a503b680ee08ed743b52f8c035328a160767a1b39169e0452033f0e2d1eaf411e514be8652475fa6a651b2e8d9a46cda1b390cf00cf7067d019f80d4c06c0068f035fc19f6058821d921458145c0518079b23ca9870c0a1603be2114827750ea910b60aca056310eb023790e7e0e98b899873f074821d3908ce1cfc47e014be875c475ba285c169eea560e910e6e149d037a2104065043208ea303ac4100508f4c38c4226022681dbc0eeb077781dc17c60438e1d9f0b4f1e4c395285a781619f3341d781d7e8ebb215322d3c0eb0a0c986290b4e1dbf20c946eb287ec1bae074208069080da5ed0b4a153452dd0b8a7d2e1bae3b5a7e854208744f3a5d42a20e909dad4424d1bf68dfe438021ba01bae06ee073d01cd01d0ee35685af0a9a14be8d97507506cc8c8d0373d1bb686e80377395ca048c33382e72329914ee0a460e5dc35282eca18ba05c429580970435246eb837f821263a1e86a1073421a4be6e8653238680e20071c03a10132885b01516080285ce46f301c281c5c04c5420c812b0087485d943213e3d8832870882e7232990c84064002ecb052432cc11e9194cbb5a219940ac9dad3acd82d88b9a85870e9de057c2979c5fc2de866b411e909320936120d06ae46afa19e019f40d9706df836bdf794346d1a3c8d1f433c033dc0cfc0dab06cd037184c60fbca138cf2aa17ee0b4e854d42a65944b0c2566f4420a0b0c3ad25f7687c4085e8380606eb837dc0e0d0806681e337a1c47b8d58200211e50ca48fff022481128112e08f7047d01dc9650c3826455f9b5787ff21d9917ee39ec4fd50766823d21cf91cfea67446eb81bb80e620dfa4cb10748075faca26153445cdf07c2e6d0ca48d2e06df837284b128cab44b7217b194dca559944c11e91bfc071c039701cc46c80241a7dd6822685a4393105871038c816a1d9a161c42cb428a10aa074ee3eb6215a3b85823d30b091bae0dfe039881d08201a05cc5d3437d986eb01c840e683ec41d8037d985cda60707b3e1366717013220e1407341072afb11c5c4ec0852fc17390b8405cc472fa1cc50dd00dd70727839581ccc072102c4c16686eb2e7aa0e9d08650ce2054205438403519dc074043a123a1d0dd00dd7037701be80e100dd60380109090b040ebe07570297d1ffc84e103ad10a111d8e0eca03b323ae884668a5f450f8f7f4744f090e1d940766475d03b1c84900a5f47ff21d6108f088ef5a078b24474aa089b045b81d850eb88eb7450b08a447d3806380fd72faf80c503672106f81b711b748dbb5df8019e00cf40cf7075fa34b80d5406c403650365c1a9c06e406af02c1869c842514533029a813fe89df44af2f18852fa19491ffcc24b1f8aa3059252c297d0a4a1040780b0a5f450f8e9dc1d743dfd1f460ebf876503ab81d8e0a5f47ff213841d740ebe03ad108c110b63a27075fa1d99846420c90eb10a5f450fbc86a1142d03c74aa397f052fa1d991d6e8a1b779b075843b32297d143e3dfd1ff60e90023f0421e48de39779c980ebf9072afb10131eb98c1d6d4146423503b28835c0ebe03ad108411d8f0376840e2e6e83684202442d83b1c840a0ebf5eab908103b0500546eb49f2c4dfa2eae7494e02e74b883267dda83260a29080283d411e21d7441e207638297d1d7eb91d03b32eb000ec0c02242860286e0f0433bd19ec8cfb538aa19e019ee067e06d581b840d9cea96210406514328305517518862e063f0e221d2ac3b1c83bb0736194c875c5df68eb782e73072c14be87665e23014301436076043ae2f97875bc11e91b9e9f804a5ba1ba01254d02e0b9cc1bb5e2301d81700c3acd48410375c3e203a8c46fb81c180e7c31dd423c305510ca089e6229b3935452fa3ff970d487664fdb8339dd7d426fc22ea851420562faec1baf06820b043f4246eb837581bee0706038501cd00e7c419e44df83af80eb4051410648c18dc9ac3ae81d5c0ebe03ad03b1c82dc3bf15de88832414beba561d2a81d711d6e8a1620c581d991456415408f10400452fa3ff9191e0ce71f5f0145075ce84785c9aaa558116e089b1c3521d85828e8525031c01b711b748628051d019e00cf406aa06a7027fd13be89666bdf0a5f47ff2e02c723a07664673905840a29058e75aabb0045ef296194ab105203b0c297d0a140a1b1f5b011e111de8eb75d603bd7852fa14808b64297d0a5205be124f040142e72e1cd138e10821d46219410bac05f404c721070257416e1ec348181df84ddb43b0d03850a140eca02002297d1ffcc1264271014e00a720532075d03ab80eb08ec70288828a8144c075c43b323add81963ebe12aeaf9a078acbecd42100108408e0bee80276064ca07e216087e848dd706eb01c840e68411c0eb1065254c6c0fd876383ab81d740ebe03ad10398821205110515028980eb88766475baf7f42fec3c3a1f5281d8174a83afe10b605110515028980eb88766475baf7f4787411bc03b02eba075fc31d8655c3b1c1d740eae075f01d680eb0c0e6051501d997bfa3a4008fc01444144c075c475bb036d78743e68042d81d8181c43afe14be8ffe4673828a83b342c3dd74502e91d8e0eca81bb376708012d705e23387e8200211e5819608e64239211781174040c4227012011a368678036e0325d0c988c6f47030d1a433f036f8192ec0110c9904004212096e8587016181d7ebd570ec10e7a473f21ba01bb40e66070b3e7083ad03aea05b410050830f9e21d5d02c63ded023e14be8a1f1ff60470a03e3028c3ac502b11bae0dd680f5071c0398844310b98847a46532e85522468cdf41750a5f450f8285c14340eca075f03b1c0ecc875c475bafbb4811e0ebf5e2301d81700c3acd48410375c0e7d0202744e3a704f9c0301815ae8ad646eb81cc40e84110c42e6261f51cf486e807333ecf8328a19410c5c0c5b33a50eca0763c0799d13ba2983ac3005110b60a5f47ff23af8804c406303b32339c09c23dfd08de03afd7e848dd7039081cd0803eb8525f6202a7c56bd017080b498b54370a33dc19ec11bc80a909bf18cf4050852fb014d0930092f086922178802c3afe12fc3eed20250fc0860c68ebf46eb8f118759a1d8208f289c61c352fd091bae07341d38042081d7e9a8e48de2217819de8679467b219f119f68678033d033dc19f4067e1c6e81a280d5c06c006d5834bc0d400d5606e5834780dc206a503670f7243b0c207c08620ebf600ac01f852fa3ff919cefa7608028dd6038501c840e683927040f2fb107af2263a74e08dd77e850a5f47ff21386008431bd21ac297d1ffcbfd120052f5b83b34339c3b34100114be8b9b432923ff90ecc8ce71efe810317fd83ff448fc2346d1a3c8d1f433c033dc0cfc0dab036e036681b8c89de11cc8472422e011e57fc88d9a467b834788b5c1a291a34a572033c019f81b7c064c52b5239e85cdaff7d1a34a572033f3dce823ca2e6d11cc8472444f8117009008d1b433c01b7027b40c9745d5a17a48fa4297d1d7c3f9d4535047e11a368d1e433c033dc0d1406a603520fecc7e848dd71f7681c840e68073e084101945188e3fb7075bafcbd744ee02208a4047142772776d2bec17397e848dd7039a01cf82104065143282311c7f3e0eb7462d818b833a405d9422881d710c820471445f87618228025384efc100514bebf2a1f768fcfd7d163ef00c5a8e2590d148d16468ba19e00cf40cf706778346c1a5c0d46035501b101a9c06e406d70fdb5103e0450040f2fd2814be8eb65c35012e47e040ebf5eab81d817e84b80606eb842080e14073e0262a194509440c47051d09df82002fd480818b86a1f8103afd7aae384143b02fd09700c3d5546eb842081cbe873e1c7181ba00ca2865043b0a1d00188e0634045f0df807e361d7214be868a468b219e00cf40d1b06a3035387e848dd7039a01cf8210406514623828e92edc11e91bfc073171c3047a475bafcbd3e703a271f812e02174de386a46eb81d851bfc07310e6486fed759e17320b9c8ca6475faf55c7e4c1d827ce204005e91a1009eb7ce018759abd5548410375c1cbe873e0374019410ca287407e010a5f432923ff97e2a8c2f1018befe820022e6d0ca48ffe430d2fc24208009ff4655a2f58096c86687deb0479452fa19490a60052605270fbd02404e89c7246e8a60c5c0c5b719b0479452fa194914ec9040051d832ad090085be7167042616772cc419570c1659893aa61ffd09c60f213c4e1b7f0ad75f678ad686eda7c48f18c18584ddc297d7d16928e0db88dbe433c019f80d540d1a1f61293b82888ef7828a028a8783c297d1ffc860a028f2cdd856ba2b597daa883b05e73a4b8200afb2c098c842c103d1fae431c37da8200afb0c2e74100108247ae60b9cbec4056ba2b59098c8a9f05f505d996bb05ce82ad37f882750470852fa3ff909c0f04619ec90f97ccf125e19570dd646eb8e85522468a5b4183383046eb83759c324373d1bac8ddb43740375c0ddc0e7a03a1039a8210406515bf0065084cfaf2842554f10c7cd0864c48fc2f7400c4c129652fe11f49da4bafa834ca34d90cf00cfa036f01931192e8c6f031b239e8200a25d8103c88ae04f3a140823b4287deed446f1e4341ab91abc8678067b833bc1a360d1772fd0dd706eb01c280e68f9c20b9c8ca64328219450cc237e0032caf9ddd134106427b417390bac05e6025f04c582ab3e5f9d3005459ec10a5f84c7ae630264437580e1407341524adf5d32cc2958c55446f1e2b4f8bc32941d287bf81dc6216c1b1908de0eab522566a9e0c722f6e75a640f608008d974367219e00cfc0d66067d84fac567416e07ca4295a172f05b805cba98d8c31c19491ffc8ace4c00035991ace861a433c019e8184c597a0b9c8ca6464d019000c8413c5432ca18302ecc1005109e04280a130fff0345035980d800d8f046fa2b390b6c05980b21084f103d0a2b11dd0cef467da19e00cfc06dc0367019314c524f2a0b9c8ffe42ed02a5c189c060902ecaf7a9094451fa175690ba06370155817b68ace425a13eb820023ff9189c0a97030482efd159c84a8355125a609910ca645c7816e08d3442e81b5c186a0dc262a608f48ca642e2017147ae419660ca4864c464badf9d0c4adda20c52469e7becf7ee7b3c3ffa17368cfb49ba9b2b8329296a87ff42e6d19de8cfb433c019f81b5606dc03670325d0c98a27005db9323828a11738329232994bf80cab57aca16f00cca991e0b9c8e660735bd8386d5af5e10cf00cef23791264172f3c8648de27e05eeb4f1ac7ff433bd26ea0678094b21b700c988b9b45cf133b86df11798228815302c84227c16d416427b8c0480444fbdb9852fa2e6d1ffc88bb0527811c114ec9d9c5c4a0f6ad0c1209fa44b38bab852fa19491ffc951342b10f6b10a500cab45b504e4c164e861a431490ba8af88a5f823ca2e6d0ca48ffe4617832ec133409b64655a81bd124c0cd642f6096e8583b9ec852fa341c0d140d2b034f03598708884725dd92227c08a40a6a068f221f9ec2435991ad48678067d0346c0d18eeca14be9cca716f09770bb3117d03060576867b9b7585f585d9829d062d51b7e86e1433c033dc0d140699067b3a1282160ad686d5a36b90cf00cf7068d8345ddd941968120c89074c3504517ad50ce70228850307abcf5927ace91f844a31f1a847321a290cf0dfda1736864c4627018941756a5fc27fd0d9746cd219e019ee068a068f13fc82541a9a87ff22c1dd05411e91734a0d575473cf65ea40a5f823ca3ff937f690ba047b01869182c464a0c529626093011f8468da34790cf00cf70345035980d800d8f067b035f9e954100114be840c5e91a22f8125e11f8468da1a391a3c8678033d033dc1acc06c506cb0457d7948f22a0ca48fff02288153008e29b6002c41b578200211e514be8ffe5e810239908e4889f1e848dfd9081890d2433c033ed092206990357036ac0cfc0a764260a1b38099c0a3f04a38e40c30d4100108f28424022e0130109009a5f0d33040045cda1a290d188678067d033bc1b2e0d3602062130538d813020800840202288153035e088e64a2081a291a2c8d174346219e00cf40cf7067d01a140d380d3f035801af81b2e0dbf069f01b040d9006da06d7035a8159c847945cda19491ffc8fff1e64815610b103cc042f5016490b208444430d232d811ec16da14be8b9b47ff2155837f68bab451f010f80950404a08f28b9b432923ff90ab0858805cf017a817b4059242c821869196c256c462ba243c129c40a208f28452044f8120110fc6e1e1bac070a039a099652104398c131f0ffe458302aac567c100109a28414133f0cef467b219e019ee068a068f3bb28200211e514be853a0c5aa36fd0dc28dc6433c033dc0cfc068a067b0347c943c2ab8704c8b1a159d10f8172f0400423caf1d40c9886dc46df250310cf0067e02288227c19de0d1b068d01031090091f832b90400423ca1894189c25fc094b24dd427fc91f40942936c85830155072b42b3e78bc86dc46df250310cf0067e06778346c1a34397626c1064c464ba31ac18dc21b9094b247e02eb84cee0ca4bc431d4a8193142c806260655a97150dc28dc6433c033dc0cfc068a067b0347dcbf43ff9160e074873d90a5f436e236f941e88678033f024bc19de0d1a4c4106525148889e908f28a5f432921b711b748dbb46df219e00cf40cf7033f0346c1a8c06aa0372035781a3411f81e0d832ad149c0636053b228ec090088ba02382e25027f411e514be8ffe4313014780c140cbe45b5ab5383292efcc655c297d4ba48626028f019310db88dba46dda19e00cf40cf7068da5e6823ca297d1736865247ff23ffc1956852806130186914740609053b22ead5eb28c6a048f8968c2e043ff9184c970a6f1e3ffa75d03b4a5df48760881eae1c51bae06567439065247ff2e1a95ad2061a46130ef7c1956a5fc49ed8dbf82da3bda852fa19491b7e11635eb30a5f4312828fcb32422b811563644437401c780e40d92a0e00a0d5437703a1c806c1d207790ab4f458701619d9ec3ffc778a3adf1eff3b8c442d8ee981ffcbb851d7d21b711b7686de5da4819e019ee0cfa06cb836b81ad4061c461d29a99dd8c47e1bf8c1d241d5e0ecb075f01d681d76076203b203afd74ba1d8208723a5a1ffc8544024e0df6475f486dc46dda1b790cf00cf7067d0365c1b5c0d6a030e230e94d4c0ebb075781d2476b48dd706eb03af80eb43a271d7f3b891dc42eb7c7734eb7c3a8cee113f6e3afa45a387619dc12eb7c7b34ee0175be3c5a76e6bb7c45a3827183c8c3ff975f486dc46dda19e019ee0d9706df836b9d534ed49125c054402a0812706fb23afa436e21b791b7c8678067d019f819de0d9706b5034684c480ebb1dad2375c1d963b5303b0aec383ac411e9194c8dfe03988424d0b6205b20b93076474530ebb1d7001d880ec83b351d9eaecf96fb2851475a90b9b432923ff90db88dbb433c033dc1b2e0dbf06d70e4e430e4ecec7ff43ff9697a3afa46dda33dc1b5c0c3a5d81876087ff2eb3574b80dd706fb8eba0697a3afa436e236ed0dbc8678067b833e819de0d9706d7035a80c388c1e075b23ab80ec2bb0e03ac2ec680a28e8d214f60a7f02a1019d819d4100d43a0a3a1d0dd406ee070f81c01d8643afd23786a7a080284784477ab24440fe2a19440f21238103e80c273083ffa0c4a0a3f4bcf040142e722b5d701e2b5a3f6e05a8032621894189cb5aa08f48ca65d75a16c40b643aee1d5ea17290a84eb3a0a8805411d6705c99d74215047584424e75ca173a0938051411df3acd5d662375c17fe0602300d07c247ff2d9c8168e0c3a54b70325d0db8867806cb836fdd52c1709a354e9ddc8e4375dd66c1cc40e84100d419d05c53e053a2a0e63074275873a665d2e040350e80874243740375c0e40073474a3100d74710dfb5d398dfe9d2e3aac868f2ea9c870c11e9194c85b102d903c5c0f8807c607bda2e59161e0e5f4398a1ba01bae0dcf07333aa89c788ffe9d3b8e8e1700c0dd70390ba5488c9a630861d2194975443ffa212a173275344dda0b9c8734039f0a6d56fd006420e58065185cda3ff90c388c3a460f9b3786cba36690d9c8678067b819f80d140d1e067db97e8200a17391bee0e0f038501cd00e7c387354b3a23bd0bb2865144e301798131c8856028284be86eb03968419216c20a840a870806a1d010e8486e806eb81c81d1441c85c04411e93e70380846eb837f80e6205cc45c302e1dc6f42c3c700c3a385d2e0375c0e42e946194c8ceb033a06599d13a3759296e8dd706ff01d08706e44320a24b246144ee1fe0b9cba2716bb010050b9c8ad7456b22a6c0a9c38350bb3047a46eb252dd1bae05c506ff0e871567c241a1bae0dd6744f0d1b5081a19e107cc11e5121e04840b21047a46ff393486ff01cc40e8439042219391c72650a5f47ff2287c17eede22183c30de161c3a191d138e86d1bae07211c93a0e59d108401863f05d9867b86c287ff218280b6815ca086c0438103d0c17186f09560290b9f68c858ca6839885eb1d0ac3759296e8dd702e20e254891c12703dece09e6fc604c04260a100108e488e64212020a82064100114be8b9b47ff2e7e10a8c0a8e03d2015a11acc867806df862d409c20ffe460b9805824e0e205c67ce7b11e1ce7b609700a5602a2a38d90e3886e806eb839980e14425a314e699212fc0eba73d3191a201b0eae1cc02100114be8ffe5cde214e4316ab95106dfa1b810dc286e248de019e00cf40cf7067d035980d700dab06bb036681ade39c9056d0305c0a920ae64565a10400844e60e08008b9b47ff29ba817568aaa030802b2d186c8a96056f0e60d107ee4da08008a5f45cda19491ffcb98802a481384182e39511ca2030e915968dab436b236b908440678033d033dc73068d1b069301a700d6006b6035f01b281b2e0db606df837281a7c06b9036081b201b3e0dbb02088104008242747080e0bdb119568ada455509cac5d5c10057130173a08a4068a4c470a5f47ff246f109c2e5460c10dcc6080088674f5b040c8c53b97185adb91e82392e5ec473412e1c32c100108f2889e0228135b9cb984728200211e5117c4cfa0800b95f08f3040045cdae54472c098b546dfa1b850cf00cf706b3036680ad08acf42a502a5817568aaf0819394472bb08e64d78135c82a48568873d039a9c99c35990d68a6f2433c033dc1b2e0dbf06d7268a9c8db94e87ff29c550c14e52e1736b9101c770bab832923ff919ecb2965384a33dc183ea3321736865247ff235990d68a6f2433c033dc1b2e0dbf06d7030e90c10060a4d4739201ffd363b6f9d2d6e120d108271ab363b6f1905420543840350e80874243740375c0e4020e545870173970a4860205e70ad786eb8448d7182e2560c200aaa0af5387608f10a2b7043363b6cff0b9b47ff2e4501874945446d722ef8c0642e6d0bb80bba0fcb056885cdae4310bd40bd622290b9b47ff218714de40dae4567a33dc17b44526706e173208f28a5f45cda19491ffc8bab460f82f5809808699434d219e019ee0dbf06af032ad145c0a2f14ed0c3a430e2182485d410011b2e86ce433c019f80d320d66067d81301159eaa2b398d05861c0338dd82e6217100b8a3895120d05c202e62397d0e6286e806eb81d000e7c06504328a1739194c8c7f0320b7dc86eb08325831c176518fc19660a9215ca08f28a5f46cba36690cf00cf703570347823f057b23e70195d70110ca6583081515148e065943a02e1ec3a14df5c4c7c1b393664867e067d91bc866b2e2c127b8372a08008479466b2372d0dcc8dce433d033dc0cfc067903470351c1aae0d2a0240222e8124e89ff446f2e19d108e09ca4228040c82290592825c812e9be9c11484734830c653413a04e543ff9185c070a073718a0873d239fd0dd006ee06e7837ec1bf4a87e194c8dfe43802375c0ddc11094743b4da86ebb862884809069c3b847882c3076086fda37f90dd00dd70384039e9c394b15023d411e94cd40456120d070a039a30148653240f5306488ab06eb87dd90e846142138c3ada603a385911df0a5f452704fe852b050686fb81c85c1a411e9194c8dfe039881d08120c9850172d0b9b5c2a09da823d211902290a55209fca32c527705de09dd06290b25040142e7237580e140721039a017653f0a8bff056b22ae817d4081e441d898e852fa237d14dc11c61ffc868a468ba1a310cf00cf7067d0365c1b5c0d6a5f15047a5bfd8ca6855d081e9c05811e111de84566ce3047a4653237f80e62074208862173116dc0b6f6ff3380b7043065247ff82ce9166e8cce0b83047a4fa187ce0701084784477a375c1bfc0731088621731122e092a120d065247ff2329c182c20510c350ab702ae01765153e207a0802886b0437881e839a01cf9bf8411e9194c8e66439a21ba01bae0e5f06ff01d08221885cc42dc816e0221a241a0bb28a9f52af040046778103108a209464a7711bd36a905ce5bf40a6d50ca28ad6456ba2f9c179617663966173a17368c974326231b8906c1001085c0430081905ce4653219080c8005d94316065988a8296c85a3816a077fc10050b9c897704bb0abc82ecc173912ae04ac18a385d9823d2297d1ffcb67f1bc6a160822468dd706eb037b81bee070a023c223bd0ecc8ce71bca8ded94cd4090646fda1ba01c6c2dc50a8b18a7023d2dec40a8a9fa842092956023d2d2f46f46078907bb01ec01eee0edf074f0b714120cac910247373a823d23b1c1d94075e03a403ab80eb22dc504832b244091c206a045b2207d002411e91ffc8a77024a0241922700ebf4583876083b32297d1ffc8ce702c53774820022e6d0ca48ffe42a302a380f480f6a03d822b2d4de48d66435a235a90cf00cf7067d036fc1b5c06de41730eae07650db940eb20a5f47ff21385bb2c19490c988c97531aa189818d650460840042113ff040045cda19491ffc8eba1b980d2f46e988546054703da80f6087b24565a81801acc8d6a461d219e019f40dbf036f01931192e8cb6419f047a5a63adce11d8e2a61074f0161841aa112344832375c091c114306f7037dc0e142c91023c281a85ade22da519e0ffe47bb01ee140c02eda061d218296b541658681e295642002100508f48b9b5b74a1ba00df40e36072d8397c08f088ef444d81194119e08ce0483237f91bae0dd6040f222b86e22854602a401ec10f2c8b4e5e7936fd59de02d381e5e8f3b43140297d1ffc858602e10d9190f70b643032d015150a4833cc451d0305c129ec6461ffcaa610797a3dd85ea686dc46dd236ed0cf0067a067b81af80d820dae02c3016200c388c3a576f8a5552fe411e91bf60e071b520906823d2297d0a6c0a1b028601d646da88f2a479b240f51bae0dfe038e01cb822468906452bb6a88200211e91736b6b742a302a380a900f6a020401ec10f2c879c45a7040f5206c0acb46eb89bc91bfc07050891a3078120cb6a402470295c0f64b6880fca8f1f823d2da511bae0dfe038281c700e5c112344832da90697a2b3f54678295c1e5e854545230b5b90b0cd8f20b9c846505c3823bd596c86fa43740393c1cac0e7602c482cf917ce057c024b24351b20c10051bac0df7023c223bd6d12b4bd44670233c103c88ae0f2928cf5aeb04b80262241451bae0e1a038801c70137691760a8b0b0e0891a375c1bac0df7071f81c840e68073c023c223bd6ce236666c990b4740c10401423d222bc4cd4081e44832215c1bf6856943740165130dc100508f4a956106a824195922092a024a0231c3f5085cc440f2397d0e60841a041d0452c0dd006ea0fcd015a50c8c07250575a45a00afc884e0802aa9f0200a1739103c885769230ca645bba0ac965e847a872d8397db1ec295c322c29680b8a054545cb2a72c653411e914be8ffe42408241c69ae867206730339c14d60a6f029c8d370569e87665a72a2c386a560ec71aea0d7806c3e36211b0ea3aa86b723dde1d2e35b90f13074e1adc87b0823d22e6d0b9c86525af083cbd1e9c0e9e0655a36fd0dc28678067b81a9819ec06a406cd0d811188e35c5023c222a8122c30ab062b35e388410d7b86c00889b6b6f040042772277d139684a204f7099650e108e164374037681bf606fc023c223bd5432883e04a7040c823d2d03c68de354144550245c122c3385193f8194166fcca3e0bb28bcf175707486b730400440b0205c0eec107f43b4a36fd0dc28678067b81a981b34d74e1156d6de08f48b9b42e728ce94b788c4702ef02ead179e05d95ae2811e111540916615706fa46fb237dd1bf486e803750375c0ddc074003a281cc41cfed6da6ab435ad182b047882e72329963ba0c9f42ecad3a821b232b913080659823d21739113608aa04558245c122c30ab02eca2f3c1d7404014329232991ffcb56c0655a36fd0dc086e1433c019e819ee06a606d5836a819ec06a406cd03add6af08c470884ac7751bae0e7a438c81c700e8c2a484374015150cac066446e78ca69181c081e4577030d908cc0614426b0a5e820022e6d13be84ee449d095f513dc34fb05d5a12a40818883e65290b9b432923ffc18760c3e061f81e69652004ee46a7a1aa519ee067e03648361c0b22859242a485b6823d21739194cb40f1a378d505115408ab048b82458615605d943208b4450cac3291653504794329232ad0dc08dc6433d019f81a4e0d1f4d4f0ca6423c21be91bee8dfa43740375c0ddc0dea072381c981cac0731073f882c00a8ab52c42dd01965655a88ce64f7319254910401423d232991ccc8e67439a239a966f406e803750375c0ddc06fa070d838d81cbe0e7a070f81c601cee0e1a06ed811e111de889b0455022ac122e09160245022dc103c8b9655242151508cc042902de0337c4ce28c47065f82be85ace84ca44d5a128869e6d3c608008b9b42a302a380f48328803d92c5e83ce43ddd6520c3a61d8e34ee04ef8eb78353219e01b7e0eba316b047a465322468148e1879172d2d2560d7040045cda97a83ed20bab426021305096497a20b0434d9569f0c5b0cb32d2518358766823d2329969848916048d0291c08f086fa46fba1ba01bae0740039881965569e85c4172d078a03dca1ea00f82077254c3328459d50d1d468f0b4b71a5d03e19169c1ee669700b461ef505a53f05047a5a56a245c08f086fa46fba1ba01bae0740038e34a685870b4e017348545472fa1ba00e80d2960a8a8401423d2d1e408f088ef4455022ac122e04561a3e8c60d10ae042902e72d238161c110c46eb838fc0e420ad642b4a178855342c3c22188b9a46eb8397d0e608e3f039081cd00e7406e8037501c301c3c0e2f039301d15706432992096852c06ebadfe85872d5d87ff81f29168e3dfe66f4340f1a3322338569eb46968d1071c59d72375c11540df708f105590b3d0b0e4139076645a70ebf8653223bd0df48df646fba1bf10dd006ea06eb837680e180e1e07178393c1cac0e7606ef81c080e1c072a03a281c700e620e160391015156880b4431a20a32990cac0cdf152422cfd16de1626194c8cdb18c9065987ff81f296756b43902ac816810b141626194c8cdb032cad0291154341502c48d0681236866202ac810050b9c8b3e5a0f01765190e0bde02f8817d014bc856a456b220ec15f609ab026504de82e722a7c083c8bc60ad50401441b045cc09888a070c8b05ce45bb0cf3c153c05d9455bb3d083a02a6c90dd008ce037d08ef8200a173967ba08ef437d237d90df886e80375037681b9e06f107178393c1cac0e76039501c88103c855c19f602cf90b12845605bb0cf3c0bb28c8702fa0c57452f4173967c40a5e46438281c0bb2885a457d815a50bc42b5a0b9c8a560447019150be8216a080288ce0467820791b9e86e9437401ba80e100718073b82979679a191617bc15aa22fa0c5f165704ba20b1065247ff2cefc0c9286dc46dda19e019ee0dbf19dd236b8195686680c390652431b0a728655c3e59169c3dda1736865247ff2365c1b7e0dca05d5a32ad183e0cd657ac8a6dc7a3c10051c6c90570e390b4e0f75040142e723299654c327c19578cdc566f4338519c62195818fe0650464fa17840bb2acac05ef8151519be3393040f223394a541ba50dd8a97f0375037681cae0729330b05ce5947acdf80ca08c9f42f08a8702ecc10051cf48e7f437401bb81b9e0dfa20a705ce43208c124662c17661ccc8734473521ba01bae06ee037d037f81bb6a87e080285ce47ff83dfd65f6328f59962175866a88e7a473da39f91cfe86e80375037680ddc0dcf071f01c881bf4081e423c223bd10ae045605a301ee90bfcc13a0b9c8fff18eeac978168c07ba42ff019410c8405f105f3817d066828df6437e21ba81bb40e3e0391304e8200a23bd6306842919968c051628e8708470ba37680dd006ee072f0391c0e4c0e4605c702b590b0a0adb0b0318ac1ccd040142e723ffc6628331602eca39991cce8e6a437401ba80ddc06fa073b8376c11de881e423303238168c0650460307ba83160c24064fc10050b9c8fff073d239ed1cfcb049037401ba81bb429fb14fa039980e8a07220477a20790bb2917d042b818b00cc88b4602f0015a83dd410050b9c8ca647ff8195865b88e7a439f239f91cfe86e806eb837680ddc0dcf073301c701c2c0dfa040f2151511de8856042b8336c19bc0b4603dd2c0f40bb28600131f32b40200a1739194c8fff195c811e111de88ab022b02d180f74b2c34300019410ca28cdb032002f2c0a8ab183438e2215c1bae07210ad505ce4653217651ccc86e8071b01ce00a8a8c67066d8c9f8653237dd53f68dd7066d911687ff831f80ca085fe05a307ba823d2245d80f41739194c8cdb066f8a7ed0ca08bdf0b43306b593e03299615632680200aca3d0b74329a58ec8ca256b842f5866b4173911deb17414ac86fa85cda7c047ff41005103ca9a260b931d908030b460f830ca6432cac6610e84b19046eb904b85a3076183d822d183d943b7d168c1dca14be8ffe58072ad3d09c2c9f660f48c7e5439326d4455301e82e7232990cac307a463f0337c19bc0a5b1524219410b720bdf056d811202c0c329960d6858218558c98d0cac307a463f0b4451156c07a626a8bcf18ba222dc62b8c97218b40c5e63310400591ea10281d4e0eaa0203025f8194c8bfe18a3a37680df80dff038d038e81cfc0e86023c2151560b80650432ca22ac0a4829db03210196814bc84d602c302c3986d411e914be8b9b43292c8690c3c0c3e061f843dc17fc314746ed01bf01bfe0e3a073f011e10a8ab05c0328222ac122e052414ed819080f348b9643e0a1e890b780a16027f216710d58867e1b1d0401590ba11998cfcc6406330865a02dd03b1c1d5c0479452fa194963f48a2e0517814601e6c8f2a450b02ff8628e8dda037e039f808f0b1dd43282226c188e063402772c3c827f4100108028b9b58f021518151c054803ce2c6010c8208ce040f2373d537e06e803d821be81cf40acb423c2c7751ace889b0623819e80d82164a12fc31b942af31dc888285ce8200a161863a888ce02e102079172c90f81b9f040158c1a20f810ac0bfe18a3ac72d1bb40524311710f705ff0263d628e8b964384237680b7806e8037e037fc0e340e3a06e7811e10a8a8a5e426b30c0852fac681107c08ce05870c6c51e768a161e5f0a5f432923ff90b0c0b0e03dc21ee51e76a692087b832ad172c8a4e063b016f0616c8c2659a70401440f2373d1bb686e8037701c201cf4c15e194cb038432ca11580e80a94708f105ba33090a9a5c050ca64455811e10df48df6437401ba80e220740038a027380cb28c5b13d50401440f24fb8234c100117368546054701ec92a2286524565a994d1acca6f2433414a08200a329911de86fa46fba1ba01bae0dcf0378838bc0e80071c0398820790cb2854542dd02e5915760afb042d2619412f4297a1576823e08008b9b449d024ec127c3154445b8c074477c2ff8628e8dda037e038e81cfc04784477a15150ca0889b02820c5083c2c10050dd80e16040f212f04c7c297d0df80e7e023c219410ca288ab031a0311c0f08a96c450b0c374355410010802847a452fa2e6d0b9c8ca642ecac0b91ccc8e67439a239a90cb405ba037401ba81bae06ee037d0386c1c6c0e5f073d0387c0e300e7706ff038681bb604784477a1515172ca9d714ed82079113608ab0245022dc085204660292016f04ce28afa041f02979188e0cbf02c30b59d09ac04ca44d5a25f8094430e91878a24ec127c078543c22285813bc89fa48a786a6820022e6d1d8e30dc42a302a380e9c0edb618b0a5f45cda19490c3c0c3e061f81e890f3487c142ce228580d88a07c13bd30da075730ca8200211e514be8876043d023fc1d3e8e9a43a623a790ea08a1602a48c2d95ed885564e0d040045cdac3050a8c0a8e03d201e710f60a6530f650eba075ba297d0ec2aa03475fa1d81142c0549185b21559329c2e6d0ca48ffe5349032ad18ec3052467b836b8187486084d3105ce42eb0c1e8605c862c02dd0c2040a8ab090064faa7ec52ce8e7a4477a375c0dd00dfe070d01c400e32073103a302e594c208afa060d013296b1cc12421b206644cce01d110e8a8746437401ba81bae0dfb073b037d85922304b08f10e37438e21ba81bae0745039f04365308411e9194c86561671a336c19b40545438e238ed1bae06ee06fb81cc808f08917172d047a569c015155aba0478448b844311bae070a039a304f871b21c710dd00dd70733305086e7a376d0dd006ee0384039a980a41bf11bf48dda03773016834c0355d349c1c280e7cc05215ac856a42c28aa68477aa76c647410051cf48e7f437401bb81b9e0e7606fd0207911de88ce02330c8e82ff0194117d68e7a43740e6b82e7232990cb2b02e43a021d090bac06e806eb81ce0fd5c1005194c865943a021d050e8486e803750375c0df40e7706eb0412c52ce88ef54b58c8e823c21be90df88dfa4374037680ddc0e66070b039fc0b9c9082149f81941131e85f40bb30a5f57a8011e10df48df646fba1bf10dd006ea06eb837680e180711073301d000de80702038701c500e720745038e038580a8aafa1429b0299c5fdeab4f56aea16097f741e397c3c297d1736865247ff2143014362fbb048da21ec5f9c2fdb461d818780c908dbb42c3033dc0f7c8dae30690b9b43ac8bf1517540eea03d0a1e6554c20a5602c30bea8132c20f608850479432923ff90a32058607a7a305c1874972a09a3040045cda3ff95f688546054702a3c5ec807b1460baf6c8653216e816de065942960273830dc1e521236858607570a9845f542f17422122c38567e8a5641ef040142e722068106c2fa40c018f2f8c35a27390a0213120eb22f8755a7a297d1ffcad5d42c10138408008b9b57c821518151c0a8f03d203da81ed6bdf61ffcaf8b5322a305c0b0c1efa1d74be264f6e30ea1d5c2a615ae10fff03bc83d781f2e07ca47b70b5750b0418a705872b40865323ff95ec807b157ba216e80cb28665060ba63c848daa92110f62f6c460701991188e2f680c990ffe461d22b9928841b5a0dbc8cfa06b502b2ca88c2c3c0b7207b0448daa92115968574032d098414de48c474d730b9b43292365c1b7e0dca09af8bab83262325d189eb2ea08f4889b0455022ac122e045602450ad3d08008a5f45cda1d995e3a2f20450d83b1c5e722f1942a3015200c50064c48a90592852fa2e6d0ca48ffe47ff830ec187c0c3f032a019311b748dbb433d033dc1a9c06c10364036b809dc859242c8a14d00b6c8adf02b88c3a83cd01e640f2cbc6608008b9b449d024f90514ba49785c12882624297d0a6c050c050d83ca80ed2079455308412d1e5e8dd7159f2a48852fabb550b0c0b0e1780214d814360f2a03b483cbd0e98a33a1736aee9075ba3ab81d7e87604314015240c9886dc46dd21b790cf0067a067d01af81b2e06c106b502ead0b248acb42ab05888200211e5314e2edf577021128112e08fe04072935875d28cf87ff23cbd0f708c4f030413f787ff2a4400f7287b8503011288200a1739194cad380fc002e692218a95602a2a20791cbe873046eb8b5740dd006ea037c81c281c7e0721039a01ce80e78104b0477a1c301c3c0e2f072381c980e80070e039281d1459aa0429042b8b8305d442e9d42ed0176518cc10f1052f21965185604de457fa132922982b6e14be853602860a5d01e6cacfe1d7405ce57298b8711d5c291002eb0b89c1d3c064602652dfd82002100508f28a5f4329216085a701f8005cd244310a8a881e472fa375c0a482d5d041f01ba00e1407340825823bd1c5e072603a0022dc119c085602148215c5cce2a0043b0a14300c701fae436e219e00d5404fe428c022585ca6b91a173685ce45cf017680bb28a5f550021d850a1806380fd721b710cf00d2e0355027fd21e20a5e426b025f825b4297d194c8534029b045d51d6e8a5b0262218a00cb284a2032d08c484efc1d2008f28a5f45cda19495400850c03b0a18e03f5c86dc46dda19e019ee0d1b06a301aa80d880d9706df83578090084fe44ffa2ead13948bda059da247c0b7c1040195705ce487e23299132c84dc052d82bfd0cb28adb48be830682bb42e6d0b9c8ca647ff2176518cc0bcf087882ead0cb28d97432d098410cf025fc0607160482e7232990ad28ad656bea1788154c84ca44cb2296d38742efd13be86d0467d06a8959f065996cd8448d1bae0dd606f7037dc0e140721039a011e111de9a690200a11e952ac2dd416ee87ea0120cad2206fda1bf9568086e80375038d81c3e071807270151555942d9e103d0401423d2b4c45b8a2b404483299a840d42a9f116d0401423d2323c54c22dbb56e2824195922048e1335081a8116c881f020e08395002c32991bf68700437401bb81cbe0e8702e622e690b88445e0802847a465327ea0120c8dfb437f21c010dd006ea0377038d81cbe0e1f038c039381d0e054542e622e690b880659432d02db85ad4ad7556ce240f43ec288570214ad7d956508b68200a11e909022d25169c07e000a8aad5d023c223bd1154091705cd244311cbe8dd7037401c280e420734070f038bc0e4c1a69040f2b55410ae0429153083afd0b9c8569456b217880bb290f102f72d67830117cb852fa143014362b3f481e8f2f85870ebf840fa005865321cc40e84110d172d26e052df0ffe460b87608200a119810ac04de14bd040146e7837bc103c8466166e0a5e865321be91bee908943740375c19be074041850401423d21739194c84784477a22a811560917022b020791734910c42330397d1bae06e8037c81ce80e7c296746fd838781c5e06505673a17b859b8065614bd047a438e238ed1bae06ee06fb81cc932c410055a4a1123533a0375c1bdc0df7167fa11e15986081a134188b6823d2245812347dda08f48ca644832448d4ce80dfb489c0375c193e86e806fb8396c1cbe047845cd2198016542dde08f4ad0446eb8a921122e0b6f023c237d91bf486ea037701ce41cfe98de1bee073a039f011e1592e327e080285ce4653237581bee073a039f0a59d103c8478464fa17580cc2a86e08f4871c03988151512562e5a0e38074602a2a199114ae05b80f3d05ce5671a327d0bac319e08f4a96754fd8375c08f089175491062a4bcf0401423c223bd53b62a19566a810a426f4100510ac11a61ffc861c466b262c46d5c11e51ffc8c16061d236ad0dac8678033d0346c0dc8048045b50cbe823d211e109e40c9f473d21ba01b9e0dfb10350906831a0145053940764592b047a4477a1be90dd00dfb072783958120c858905c38b3f8200a11e91c6c8e37438e21ba00dd40dd706e7837ec0e720df7039f011e111de8c9f550d82079118e0906445581158633c255c40f4af0114f60a7f15ecac8f823c2b13c477c11e9194c8fff14f08b1f10b640b6607c3aadf019dc0f8e559c83cfd57108c6e07bf2233c11dea948167f040142e723ffc58da84a0025081e3119dc100d478f21d05567206ea03c321c5850742e6d0ca48ffe56040b13919dc100d43a021d091d0e86e806eb81bb80df40dd60380011e111dea9db16278b1481f0c8f4754db831dd5b8c81a81156241a56722b8846370f3e9604847a85cda19491ffc8fff161001f29567207a055a5210050b9c8652465323ffc179e0c6e063503dfd195688cf032d023bd0df48df6437401ba81b9e071107158393c1cac0e6603a001c50141e850942eca196509cc8cd7059fa16850b12842c031881160cb0411e9194c8fff0647833ac0ce8065943a021d091d0e86e806eb81bb80df40dd60380011e111dea9db07bfaae5d18ee07a054ee104b96028ad3d19dc1d9a1736865247ff2ae210bd20bd70637031a80c38a6f20655a36ad0dac8dae433c019e819ee0d1b069301ad80d7c06ca06cb81b441b9406b9036081b201b3e06e406dd8af8116bc05ac03dca1d40182c9e2a1ffe0ea607bfa2d680f748acf4ba2a76d82e721949194c8ffe47ff831181d5607c9467701f3156720f4655e322d780b5807bc43e129e2918d64dda57108c6e03e12233c11de9829141f0b9b42e721949194c8ffe47ff8ae450bb00622065781f2557282b4a55d3099d80f98ab39063703d190f8488cf0477a1be90dd00e5602e10b3f8200a11e91cf48e7f437401bb81b9e0dfb06fd011e111dea9db03e1231dc56783d1a1736865255c70ffe85af02d7c54c21ef256e0ab7c15c2ab4f85d5aa7b51b2ea9b7033c08314655c2e6d0ca4ab4a1ffd0b9b432923ff916bc05ac05af8ad0154c22b730f730b9b432923ff91ffe0f8742d602d7c1efc8f8e4635831b8544232ae08f48ca647ff8ad510b6205b2078b83e1d172c873146eb837dc0e7c08ef55ab03cfd119e103d07bf21e6156b00f8e54f6a2f3d4b3c297d1436a5ba56722a221f1d075a56a304804293104095300ad381ffe3b1a1736865247ff2acdc17568d97433c036ac1874861c43332b3a86eb81c700e84618654c23dea52203cee0b740b0e22190464023329d890360652852fa14314c04100508f48b9b42e721949194c8ffe45e7817a40c388dab436b219e00cf40d4606a70a98455c2863a063b831bc19568f7a47c3219685608846504670abc453640478432ca1be91bec8df745c301ba00dd40dd706e7837ec1ccc0ddf039882079120c85d945cb22568153e048c083d040142e72329911de86fa437e21ba01bb40dcf072b039980e800e1602eca19650c042a7f02642256840f4100508f48ca6423282338559429b2040f219651b9e8dd645c301ba01bae0e5f06ff2a8f84e58194954c22aba07bd23d1d559004784477a233c08c80f86431c832ad0cb42acf46eb8ab28825c32991bfc071c03a10aa3832cc1005555011ea080285ce437d21bf10dd00dda06e7839981c2c05d9430101321131e895a203105ce4329231b818d40cab432d0a9cd5512aab0154388ef8200a11e9553c2aa5079f2119808c8081e420e022a8229083960802a9db4467037f9103c8dd7020e20e5823d232991b9e8dd643740375c1c6c0e5f06ff01d080cb2aa8e079f22e1808ca1e33172d047a4232014b0120c89160a8b05ce423c21be90df886e806ed0373c1ccc0e16153e85d985c3015702d0c10050c0404c844c7a128812b404ac103d8207912ec1e52194c8f3b43dca233c11de86fa46fba1ba01bae0e5603a001cc40cb28b860296017310b428af74427055e52210c8f03292a831536e0cab432d0a89c543aaa42551c2a950542423be0802847a442b0231c120c8917048b0a9211bae070a039a042084c7c32990e38073103a10151522202e5a1ffe2a3b45e7831dc53e829fb150f0f7f85cdaa8847ff43998841410050b9ca9a203282327d0bc20bfe08412a7d01ccc881e437401ce150dc100108640568420b04c186fda37f90dd00dd7073d0a8714b3c2ead418c365e08f0a9db11df2a1208f10bfe0ca108af04570c678200a11e9120c8469445501be14c70207a0df48dfa437401bb81ccc0e7f219f29ed45e78a59d1bae0dfe14fa0a7ec08f088ef4200aa80053fe207a08cc1d7208f488aa0483211903ae417390df48dfa437401bb81ccc0e7f52c905ce46e7a376d0dd006ee073d039a94b242e6d0ca48ffe45d5a365d0d988678033d036ac1b6e061c43330c7a85cda33ed4e12867e02f49b2a823229a38200a11e9119ca6965346207a161ca70608f48ca6423c223bd115e08aa0483212501254054545cb2331c5bbc2e6d1ffc8dbf4370a19e019ee0dab06cd0817030e411e93e86a5aa0b9c8dcf46eda1ba00ddc0e7a0735072cc328431d80c74a6520e7c296742ff06508200a11e90e8087424743a1ba01bae06ee037d037580e0004784477a207908ca08aa120d0401473d239f91cfe86e806ed01bb81b9e0e66070b037e8103ca659420e047885cda19491ffc8bab54c22365d0ccc83d608f28a5f428f041010c5404f80293013b9114c120217368bab431e2522c366431bd4b7c11e91b9e8dd643740375c0df40dfe023c223bd08ac0465120d0a5f42860286c1dac903d0ed329370ca50c6e0635a8cd94a60a5f8467081e823c24431122e448e0b9c8734039f017650ca085e1193f05ce42ac817080ad28ad642e6217881cbe85d943740e66855b081e82e12946949c865282e721c280e68073e149f842080bb286420ca10500429889fe82d0a23bd1cac86e80df52286023d21708303a88ce023288270483417394cb2908202f30651852fa285c4fd432e8196c1646519a8ca751df0652548e0a335194e28ef49fd845e10ca48ffe436e236ed0dbca6a1033c033dc19f406b00362036b81ad4061c4565a19a00ccc059c0ab10b9b432922e784dc08ca7131e232d81974064c46dd219e80d82164608f48a5f45cda32991ffca8cf428d028d8146e078803d303d5c0f5807ae07afa151519ce0e36438e21ba01bae0e2b073301c2851da28f545cf28e0832923ff9519a8ca71477a4f60c0542e6d4dbc3ffa14be85ce450f81430143628d7077d23cdd1e5685d94c23a25dc08cc141a0b9c865247ff22f3c0bb2a8d713702329c182c98f214be8a1f02860286c1df48f374795a5fe4c23c1d201d7ca32e4da29b6e0dc232ae1d8e0400452fa2e6d0ca48ffe43b32339c4f14a7cd5442a36fd0dc086e14371219e00cf40cf7067d0341c1a56069e06b301b001b5606dc0362833d81afc0d9a069d8187123781f69144d82ead4da285dc05db8143015968648421109c580ccc040c535f210450334100114be8b9b432922e78510605ea02f482b2d192e8648441301430196c058c0206212a84e0c042013f9a2ce84fb021fa505ca83a50ff0a5f47ff2286c182c9b8250c28400452fa19491ffc90e6030889bc80c388dab433c01b280da20dca060b032ad18d40528066b2a1a015968bdb441324cb823ca2e6d1ffe0bda02ab09625124c17020ca48ffe542ea307c9bb43ff94de42709030e236ad0dac8dae433c019e819ee069c0368834f81b7604c91421a100114be8b9b421102f5c08188c9742080104814ce267a0800865247ff22b2d104c040c421082f6d18d44dda08008ffe4555018404de4061c4565a36ad104c0678135821ad88674100117368ffe540a09bc84e12061c46d5a1b591b5c8678033d033dc0d7c0d970360836ec175685dc05db82b2d0c908422138b010310822164a1ffc8609020022e6d17568d974366236690d9c8678033d033dc0cfc069e06b301b001a4e06c5068f034e819f611bc13f7215800844040c420801044082427f34329232d819742c9e14bea5fc4a0a8299c0992267a08008479452fa19491596882602a481031107e042009c9832ad4bf886660334819a014dc050c050d82cec124e0480448381d681d96076403ac21d851d6e875c43b0216180b5860ca4dfa27bf4f6d0b9b432923ff90bd405e9060f82b3d19568d6a465b033e80dbc19221ffc8dbf4370a19e019ee0d6606d5836684d4c18721736865247ff29ea4159e8d6646b529bc90cf00cfa06cb81b784eba2eae08008b9b53d0a2abc0bd426f2138484fac2b442e6d1ffc8bab46cba19e01acc0dab036e015a1354e061c42a48297d40b68a1f028603b2c0ec8075843b0a1d710ec0858630410b9b47ff29c5418748dab436b236b90cf0067a067b8346c1a4c06b6035f01b281b2e06d106df837280d7206c103640367c0dc806b406dd89db40ad0a70122b5040045cda19491ffca7470565a15240a980a9702b6010311756883f0210010844eb28c1f02f4832ad0c4a192208f28a5f432923ffc17b6a6b00635031b81956a63c45bf8189414dc05310533832f9124e0b6a09010400423ca297d1736865247ff815800844040c420801044082413e705d5a17a81554055605eb82b680b100c974573016414af2053102db232ad11ec8abe08f28a5f47ff2916d09a484c94535014c0147c0c26024029b1c19aca71609e4a61d90aa80887063da249d09f89626165e16221ffc8cef467b219e019ee0dab0f898c3a832ca31988a6411e5121e0484164f0ffe4677a9bd867b43ff90c1405490565a9b1537941001300a9454455793eb85cda3ff9181e05dc05db815a14d729bca0cf00cf706d581b85375c3ff91acc86b4433c033dc1b7e0dae0c5a861c820023ff90c10054a061b22b2d0af2042205732104020643ff92690991a1756a5fc107a8d9785cda19491956a0f9433c0365c473c0bab43262458483e42e6d1ffc8dbf4370a19e019ee0dab036e0366824cc30ea0b7c0b7e0ab10b9b432923ff90bd40c1f0565a6980655c2e6d1ffc8c0f05db8523c324419491acc8d6a433c033e81b7e06de0655a1998324410011ffc861c46d5a19e019de06ba0206220fc2bd4249c24042e6d0ad09aa1159f0bab460f8cab87ff21b711b768678067b8365c1b7e0dae1345061c85d5a1b310cf40d2f06ab012d84ffc2e6d1ffc8dbf4370a19e019ee0dab06cd112985cda19491ffc86120308032ad20f82eae08f4a66a0483237ed0e0086e803770397c1d0e0b9a533b85cc860f0670932b8ca682e729990653411e91cf4a662224b05ce465321945193e8bde031083368647410051bac0df70477a11e1118e41d20c400621193f047a439f239fd1bae06ee0398837e80b98892a11df10820991105908f10b6e05950196519b4327e08f286524565a35990cf00d1b0362036fc09008cab4230031d859dc60845cbc97f030e4297d1736865247ff230ec0c3c0f97464b2339c9fb4297d1ffc8ce710288c3a837506e986338c9f8866074585cda98c00c988c974627916085cda98987ff418d81174064a42382275827f42e6d1ffca16442fc82fb85d5c9324767422fc238433dc1a3c47e20800940c4239283d108a062a21cbe2e6a1ffca5fc1307a19e01b5606dc030d21931181c0c470523a115823ca297d1736865246532346c1b2e0dbf06e50120117568cab42948199418d40cd6432ca16f00b742e5e1736865252f8832ad1b7e86e1433c033dc0db80d9a102e0c9785cda19491ffc8c1f033302ead4b10325e3ed204a5098304a4081905b4197d0d4606a7035792edc297d0ca48ffe469f836fc19568c26029409b6823ca297d23f00a7642928293c13960480444f04ee8fd7a297d0ca486dc46dda19e019ee0d1b06df8357823f00cab429424a383292365c1b7e8a1e1ffc8fff06dda33dc1af40dae4b710400423ca1124112c13ba0c3495850c390a5f4314019310db88dba433c019e81a8c0d4e4b570c6e0635a05384e594b18655a309893c41949309c3ffa0b9c8ffe4617259485cda17391ffc8c2e06cb81b44175690ba05e78155817b6895e02622263d178c05d94603a39990dd01cda17368bab485d0155816768bdb425a257a8c76865288a88d9785cda3ff91b7e86e1433c033dc1b560d9a0d59861a8266061a823ca19490a30272e4af0118a0c4a164a08f28a5f448f135d87ff8249d16742dfe17368d1a4901a19f80bd20dbe192f0fff02b805b685cda19491ffc868a468ba34690cf00cf7033f0365c1b5c0dbe11398c9782002297d173686525185294010e9c0edb07b501020174e253d4535014e023f08d1b43472347d0cf0067a033f01b701a5e0dc603262325d4a7c86360655a1898144c1e5a2f9425be4a7405110f391cc509830a5f5287894ac0c9886dc46dda19e019ee0d2e06af025f8096c8a2602928928c3cb425f814be8a2603cb218984a2c8525128f8325d1b768cf706af24a3852fa19490c6c04fc0655a36fd0cf0068a035723368329212d946680d2f464ba19e80c6c489214be865247ff2138009c404b6519a034bd144c064c464ba19e80f2c8636037013ca852fa2e6d1ffca455032621b711b748dbb46df219e00cf40cf7033f033bc0d0a0d1b0697035180d7c0d9706df837281a9c06c106cf835781b5c0d1a126e23a9c1dd40ba60c09247e009c004e2466924bc126289324139624d6114424d2852fa3ff909c004e246390400526508c814638a083422805d710842103247f6903e080084794224811282384297d14d424bf519d03b590a201da6139611f844eda3f2852fa9164491c896a1250092d114d4249c23f10400423ca297d4952040c524c2104408e084fa045d04f2c53b4297d0ca4a2f05251032ad149c0a3a14ed104044f7a088852fa14e00a68249b510a22f0820021031492804794a06211c9089c4ea6080084110413011c1117e05880b250a5f45cda3ff91756a4864270013880a708cd208008a5f432923ff912fc246b08fc08cd112cc160e429285d71104c0a76420882efd08e08c0f04cd013f011740cab493e2309820f0844442bc0cd68200211e514be8652443b810f0080c22f0425b249f00a4a17f64655a41010a3c08db13bf0ffe430484d08200211e50892089645fb0400423ca297d0ca498a711c7a90850892044a044b03ba8485e0769428803b590962243502382299848708678036e0325d0c6c120745cda1b8519ee0d9a241b06aa11cf218d827f41a291a348678033f08e791b7c845214be8652431308c4813b48a6a023821a291a348678033f0365c1b7e0dbe450f040051f8090693024a39a46d721084c06410010c5023f211fd8903d23f08d1e4f8d233dc0842043031dd040052052108408481aab098304005200a19e00d321044421807da808189f0612df04004677834b80818896f42181791820022e6d0bd8137502590325d081886de42181ef7874d214403a6412c00962239a03140100108f28a5f51e92299814d40498049788f710cf006990822210c021a48876021e23d386a301aa8473c89ca031b0325d09fc86de42361ef7834f099e8200211e514be8b9b432928edd10ec043c11e00325d0c6c09f611cf219e00d5c0a7649ed01971029c2e6d0db88dba433c019e81b2e0d3e05d5a2edc26841001475c0c97436e21b790cf00cfa0677834d91c8c100114be8652427e018d813ec239e433c01a280d5c0472453b210c00cb8040c4cf38cab85cda19491b2e0dbf436304004753860491b568dae433c033dc19de069a0206210c0822418a045e02320517e08e25144c1e661736a38048fc2346d0cf006dc064ba17b00c6c86e608008b9b51b4217b009f8063611ba2481812cc17914b07210442384100117368652519621890176e0cab498aa1b810842067a069784b6852fa2e6d0ca48ffe464ba1b711b748dbb46df219e00cf40cf7033f033bc1a360d46035501af81b7e06c106af036b81a3409ca11a4a29380a4a0cab519a232d817ac186a08008479452fa29d909fc845e045d022fc0818848042c401214091008e6441305908200211e50892089613b50a7644eb8470820021b711b7c8678033f034b81a342314096d040045cda17b009f80bab46cba1b310cf0067a0345034bd18f4108425b41444144c1e52096c842108e50400436e236f90cf0067e06970346812d6842102120472832921a991a9c8678033d0365c1b7e0dba450f0400423ca8bed102e0896077508bf845f88511076b2857c452241fe41108bf241060a260ed30400423ca89a908140ea704030101808f808fb114428bbc144c1d3214bea281114208a4445d08626028f2218852fa2e6d0ca48ffe47ff832ad0c6c215f45270325d0db88dba46dda1b791b7c8678033d033dc19f4067e035501af80d940d9706e5035381abc0dae06830346813fe88bf02c408aed14d40538046b0277d189e0bab460f84fc919ac861c457785c0852fa2e6d1ffca29d1154a8aa814ec84e8047328ab90c1005dc279305c019ad0ffe4a3f230e90ac410d2453c297e14be8b9b47ff23ffc17568c1f09f9233590b808aef030e214d110a42e6d1ffc8fff062782758175688e6460f84fc919ac8434455505c085cda36fd0dc28678067b81b701b34064c50938c9782888e9a90b20cab82e6243e06fdc297d1ffc84e212ff0652434ca34d90cf00cfa06df81b780c98a1fd192f21bc0801064c464ba89c01956866606350499430d42e6d0ca48ffe465b0189040b8186a1736865242888289843f28ec7112981e510f2c09ca46a321a910d4a8678067b833e80db806e106cd81931192e8c6f031b21b1823ca297d441411f81120a13a409d00a3b0326212010db88dbe433c019f81a8c0d1a04e5a22e8238411e514bea2285118218d844208a4e064ba19e01b7486aa033d027fd1a9c08ba0240222790fe41e7013968d464352a19e019f406dc06cda16483292887813968d464352219e019ee06dc037084f28326419494420867806df832ad0c4c064c46dd219e81a9c045213bf0ca643a003a3906b41a280db8064c464ba275809f211c20ca48d1b468f2347d0cf00cf7033f01b700d480dc603262325d139686264163062813bf1f7445c394b7852fa85b50a700532029a087c941c21e6608008b9b47ff286c041c2079443cb07d9d18de21d6032621b711b7c8678033f033bc1b2e0db6105aa770d1a340bab49f50303c28fc840c4413020ac47342e6d437221cf433c0365c416a862417570400423ca2e6d0ca4868a034803138175686cc46cd274e90cf40cf706ab01b843e5c0cab4240232dc089c0489420808e685cda19491a3c8d1f467b819f81b340dc608ca0bab8200211e50ca48ca710af81e700f28a18a4667031a84326216446cba1b311b3486ce433c019e819ee067e034501a981a4e0d1e067d82769113c045010b4048085cda1b711b748678033d0365c1a9c0bab462789db8200211e517368ffe464ba1b711b748dbe433c019e80cfc0cef068d8365c0da20d4e068d0276d13b48c4f044f011401756848042062307c08b80bdb4211047283292856c429e8ca710af875c82062117008e4883f124f0b9b43262325d189e0c6a17570a5f4527018d820c282d614be981243d0a1e651b5686d6433c019e842268d4e051d822784ed419494292867806df832ad41103ade0d1406a6035701b700c988c974312811e514be86524655a1b810dc28dc6433d033dc0cfc0d560352036681a3e11f8108b0120142560794508ca28ec113c101114ed0a5f4af8a297d0a4a8496189e0c6f17570479452fa84580900a11946378847014ec89f7313f0b9b508781e58906c297d41de8a3b0f291f2e0eb905ba0cc90636192f0479468d81aa83e5c120208f28a5f4298028ec416a8480433c022e80d1406dc0b88047088928e36832923ff91a368d1f433c019f81b5606dc06e304c6430e41949419a3ffa132c20e20b9d140d0c390479436e250310cf0089e3c810a5f4329232ad1b7e86e0433c019e80d5c0d5b02950a7682e721c280e68600e12ac7e760c50045241070652468da347d0cf0067e036e037180c989254192f06700cb30dfb438021ba00ddc0e5f0743a0ce86358cab8c440ca686d581b7018748cb60c9904014437021a840f419e0182c0dab187507420c28110c823d2373d1bac86e806eb838d82218891a0a8b0c3a43262325d0ccc479e0ca486aa06df827ed0c6c32ae08f48ca6448d0291c31142e5a14be8652431c07eb90db886780355036fc3e7227ee14be889b045581e11143682121154207a08028ca642d607dd0103c88aa023c27dd90df4908942dd01ba0170c6446111c216a08028dd606fb82079115c11da148c19660c4c207b5040864c8233081e83140193113bc8dba433d0d4e8200a2158085226fa0cf01a9a14be8a1b0313014784edc19490d1c8d1f433d019f80d400dc60655a297d1ffc8c2621ad139319570b4e0f1304014477a11e1118e40de17368592432422a5c8b0418a0147413ba1b5ca051467b831acc3bc17a45d5c2e6d0ca48c974326219980bd2062505db832ad21f42eae0ca48dab46d7219e019ee0dbf06dd9638863b8b3b8655a1894182c32fa194c871c039881515198e2e5e08028ca6476583af80eb40764032ca1d050e8486ea06eb81c101bac081e44638111824b429389bb480b8314e8086194c8e97078d87f2d0cb2965a03a021d090dd00dd7037d01ce00e247ed61d940ca64765819652cb4074043a0a1d090dd006ea06eb81be80e100738038b039dc0e241fb5027307f40400e981243e021e851b5c91693f5d0eae03a403afd08008479452fa3ff91ffe0eba075ba1d850eb88a1b0314018e03f5c86dc46dd236ed0dbc8678033d033dc19f40cef068d81aa80d8806ca06df835381b5c0d6a02062120108c20aae0453028ec16748b3b44efa12883fac8b0602e0a293813fe895e0989065247ff2187115968668058b189e82e721190141e850642fa06448200211e514be8b9b449d024f80ed00f0e03c22286c0c50064c436e236e90cf0067a068d83538090088a613bd06dc48c20dbb8457011d908c809ce080627d304f5418a03264297d0a180638192f0c6722130ebf42d28761823d2448d1bae0df70477a24a8092805cc42a2a1cc90ddc38ee22e604c84fcb84d482e722b5d3f0a05e00bb3111209830fff0565a35990d688678067b8343c0d8806ca06d70494c20f005c1059ba2cd90c70118a0b9c856945ef8ad785a387b989ba91b9823d2373d1bac86e806eb81be81cbe0dfe023c278cc5cd411e12288443208f48ca646eb252dd1bae0b8606ff01d0822189850120d188f0801040042191eeb864ba1b710cf00d460355027284fdc100508f49e3c040f222b839fe8478437d237d90dd006ea06fd81c440e28073904832273813d48b6f02dd0279d12b618ca08f48dd646eb837f80e841e3f120d0c8f0e709eef837d237dd1bf486e806eb81bb81ccc07400398839fce5c42938655c1c810e42872243740375c1bb40e6603a001cc41cfc72e214be88ba029309fa8200a11e90b9c890646fda37f90dd00dd7037b0389c1bac081e449f8128431a684f4462f045a868da34790cf00cf7034c83668366a13060dc262d60ddc0e6a210507084385238590dd00dd706ed01d000e62110c473f1e32833ca19e8697c1850181e186a120e241a19de8cf6467da19e019ee067e06d581b840d9c18b522531155098305ce46eda78c50ddc060002ff039a82ecc69dd137e1e7244bf1eea842f840c823d2297d194c874803ac83ab81d94075c4ed521d781d74075a029287b5c0eb09e4545af872bd3a5873fe08008a5f4329211a8142e1ea8440f83b1c3d681eb94210025983acc083f04fd2770d1394867806a3a1a910d5c067a067b81a801a3c06e10815047e0316a139a195704004206210d119de86780d050b9b47ff2217823789b244ea8a33ed0ac80967033f076710d9c6cde0802847a452fa32991ffc881e46e7a37590dd88ddb43740375c1bb406ee07138397c1cf40dfe03a1038981cd41cb80483227381d7e890702188217823789b244869233bd19ec8b070563824bc11740678067b8341c0d14069e0370821f808e0889b04f3a27a909440c5b032ca19940ca48ec730f10401423d2297d3c52074803ac83ab81d94075c4ed521d781d7405250f22a285c0eb4081e46e7a37591bb686e806eb81bb81cbe0e7a06ff01d081cd41cb8048323afd120e10820763878c50b440b570ef8a1d8508a21b32045f86a6436a293dc08e3040143ac22d7c3c78075a103d0d1b09010ca64a5ba62d8886411e91b9e8dd643740375c0df40dfe0886211e1122e241a30fa17321b9e8dd64a5ba1ba01bae0e7a03a1061f4886410051036081f0f062389d0e2886e80375039980e800df60398039ec395e1cb8052fa1d200eb20eae076501d713b54875e075fa14941d740758450b82d3ceefc297d3be00eba03a401d641d5c0eca03ae276a90ebc05250edf2285c08f49df10e7fa777d169e0ebf43b0230180b72054e048322b5d1bf686e80e4105a23bbf0a5f4e93073fd16ce1dc003a401d641d5c0eca03ae276a90a4a075e075d0297d3b7c8a1702002776c3ba69dc93b3b0400452fa11781174040c4869233bd0930731e3b868678034504d810d1c8d1e433d033dc1aac06a43b830cef467b219e019ee068a068f136086a301aa8139427ea1d741db603ac222b8395e895704f3a1be9139c86e80e230a5f42d202d3c12fc0ebf43a401d641d5c0eca03ae2285c3b521aa91d6d0400452fa3ff90eb8875e0763814943b1e0c060eba2305c3b38096608190a5f432923ff919de8cf6433c033dc0d5c0dab068f01b8423f018b5393105f6020022e6d3ae8895e04b3017a008188cef433e219e019f406c006d3835fc17f68a9a05db0162012ae098e459321c21113606e804f3a1c444e7411e91d8e09570ea8a11783acc09ff44fd218d009c8065044f3a39e908b244960d549d63433c06ae823ca297d0ca48d5646aba19e819ee068e037001a8423f018b5053b228f8147e04804655a22188154100114be840c4677a19e519ec867c433c019e819ee0cfa0357035581a3c06e10352847e0316a09ca053b227e9147c08ba21a5040043662366d0d9c867a067d019f81aac06a5067d9d2f8e37040082062272808bc27ea0df490894374037ec0e8018b6120d05a205af816b816ae075847ff273c01d7e8748058381d641d741d0407570100114be854902b4235991ad48678067d033bc1a36068c02062741826c08a6e050b8237d113e6ca6117c045e1e7d0ffe47b503dac0f608b0734c9047a488622e691bae0e5f439821c480dd006ea04e7037ec0e04186b04832116448dc16b816ae0ebf43a403ae814be875c43af03b1c1d940eae03ac81d85142e1ccb35330401423d227b83948090646fda1bf91bfc8700437401ba81bae06ee03840389c1cf4071606eb01cd01d0e1cad0e61881e8d99212601b2e9b32433c15148213040c84732628c69b417392104095704c7225dc0bb2862e0d2f0c9e832ca25dc0c8072c60b9c85ae05cd2173130fa85fe030005d9864f218b82ecc2d7c115c11e2080285ce4653224fc094004a1027a2283918b663be120e1a6a4d3c0168816be05ae05ab86cd90eb40ffe4e4aa2c1c75fc29d90c348a3f234f040143b0216e439101a774e352261c103c864e0841211641ccc986f09ed05ce46532373d0dd28dd646eda71950dd006ea06eb81bb819360e5f03a201be00e2c0742073502e5d08d005c40284a19650be018630bb31a790cb30cef0c0d840c82590251c5d5c100538ca081e422c81100e28c1739194c8dcf46eb2376d0dd00dd703770397c1cf4074403a1039a8172e85c4032ca316c30c60c9e432105d98200a1739123687014381238190dd006ea06eb8373c1ccc0709037806abc40f4100108f28a5f4e102365d0d988d9a436726cc9350e8678033d033dc0cfc0a6e02988235c08a20d07069581a781acc0d270362836dc1a3c06e1067d821f808188480455702218370e1abc159d0a5f4e05a29a814dc11f84da8a34790cf00cf7068381a281a56069e06b301b001b1e0cf60db0011c508a2087e36eb0479432923ffc37f69bf9445d822f811ae048048692346d0a98067806b301b001b1e6d6636a293dc36a90400423ca297d1736865247ff229bc0a620a670dd9219e019de0680068d834981a7e06c406db036fc09009bce46b3a35a90cf40cfa037201a3011be8451020622ab8110c084e4493a12d00b7c0bab4655a31e80c120629059d22c5c65f4100108028b9b47ff26df40818881f022881530103c88df456721ba51bac8d174553815580dd40dd7067b82ead1bd60e4e03a1036b80c1204480877861a8200211e517368ffe468381a281a56069e06b3036ac11be8451043f06dd519ee0d1e034a01a840dc204804dbe810310cf2867a036286e1c17568609054b8186909a28ace44d782a9c124e85bc05cba397d0dd00dea039301d00089043be1736865245cf0155809540ace480e02c68195685be166f0b9b455702218159c8a9705d5a42e8096826de08008b9b4329233d80d0206c6020622ab8159c8a9702c702c68175684aa059d212d0203806390427232ad110c626a0800865247ff822f811ac040c42a602b390b30059042c9232dc2db411c911cc88bb31450479452fa2e6d0ca48ffe468d836fc1b94048048fc062d411760a4f02392345d19ee0d5e06d7029d9147e0cab42df0309819ac861a431c818245d5c6ca475fc2e6d1ffc85f832e7047946cba36690cf00cf7034503478d59419f80d9c2eae36388eba03af01d641d94074803ac23b1c1d5c1b1d48de2418cd4cc6aa4d4741d641d5c0748361f065247ff2365d1b348678067b836ac0dc2107809bb110383ac23ae808008a5f45cda6bc90a7411f8468da34791a3e8678067b819f81acc0dab06cd037181d941af70d7c21518151c159a35be1d861736865247ff218100c0a30de1d941aee0ec3045102a618a583af011e535ae0480468da34791a3e8678067b819f81acc0dab06cd037181d8e0b9b47ff26a64316a05684567a30e90bb86a6a08008a5f47ff222ec1d8e1abb433c01a281acc0472446fa14c435520eb64d53a114435328bef036621b390cf4067e069381b141b6e0cfb0d4a840c8d48892786cb836fc35321aa9075b26a9d0d688cf723010bba1757048048fc022ec2394616c12ae05d944bb898e869b2628c23942718d3bc2ab8206410010ad08acf4d4f21530155c41920bb805ea175708be08190b9b42b422b3d152e055617570b9b47ff217e817de2eae155c08860493a15990b7c0b1a063d0b3a8218821780eb2075e075701d202a263ada08f28d9746cd21b390cf00cf7033f01a281a3c0cfb0240247e0237808bb11bf0c5b0cc909bf02a2a38d90e3886e806eb8373c1ccc070a0200a69a4103c908204ab84c88d32997e8200a1739127e04a009890ebe34bb05490c58215a1316a93491acd06781a370a0609e9047a42e723299337a1a1c42dc812300b740b6f048b81720344819d20cada375c0e3807420747815150cb286704d1f211e10df48dfa437401bb81ccc0e7f02eca44ec328410050b9c9a2d02eca39991cd486e80377037780e3c0e7a06ed81941103c898706030154420f41739227605f20328239e90dd00e4f072b0661cc7cc10050b9c84a002508644131a6846a0cc88e278200a1739194c9a0a449f812800942191042350660d1bae073103a102e59332086e807138662027a41005194c99f8473d239ed0e7c86e803750375c1b9e0740038101c500e62081e45cb211643314246e33e499f504e385458200a38d9332a38de194c99ca462d8317833a406504cf32375c0e62074208920b96886806e182e7232990df20e2e039401cb00e68103d02c4817650be00bdf0284a11a10b3c8b86032ca1d010dd00e5f330905ce4653219000c84065942eca1d091bae1cd2194c8ffe461704425193e8dd70320039bc0e840746032ca19910b0c183a0b9c85d605d7018b8336a0c9f4320064d0cd6410051cf48e7b437401ba81b9e0714040f21164cafc10050b9c8ca64328a4364178c199c040f2116409ec8e27471521ba01bae074003a3165286532373d1bac86e806eb81d100e84594a0dd006ea06e781c08cc6c1ba01c5618d646430a0e840f2116410fe246e106c04f6462d912485b7817200b12167a0b842e5a0df20e2e028322839190c11a20802847a42e7265d1094004a10c63264410b2c046a31b70ebe32e50bf617570401423d265110c80195842dc8123016de09170caf218b8193e98cf473da1ba00dd40dcf038a0207912b613da32b68dd731f5045c08e505ce439a064242ecc173922188b9a46eb8397d0df20e2e039a01cf8207a06e8064fa19411d1c062e02eca17c02276850945c3046886532649c3268110c45cd264651bae0e5f4398218b80e7c06e80375043640e8007452ca505ce4653216e80cb2874043a121ba01bae0e27073d01cd00bb2862e31d5047a42e7232990bac06420c8ca16e4091805ba05b78245c0cb2990946eb874286532443117348dd7072fa44250dd00c5b03a0065983bd222ac08f098d348658df683a1063e832cc10050b9c8dd60378038b81c7e073e0884a20790ca085f002ff028390aa204f1083d07312f5905ce4653237bc1c5607400747011a00a12865945f3067083200659867b040c869f836fc205432ae0802847a42e7232990b740917027b2256c178c081e464f237590c800dd703a106598c6b21ba01c4e0e5f082c98d386f7838ac08d0141a080285ce449f812844f3c11e90b9c8e27072f839e817348651448b82f1827b4100508f485ce449f8128009420f164643028391c568e2e43740375c1c4e110c448b89e782dd1124852fa19491ffc8672217706781b950ffe45838305c0a925152131e86e80e1104b8137513760c35045c08190a5f42708ffe82b4245ec473433e8346422f808a2434a180e263e113e11c20ca48ffe4655a3058c48411e51b7e8dc6433c019f80d200d1f0240247e0113e12260c4a59920860042e0b0724dd4206438e82a2c2e1832cc1910284c45182e6419491ffc8dab436b219e00cf40dbf0372032ad182c6166194c865143282198019b41966203832ae1b76325e1b5686d6433c019e80d6c06b9056d184f83740e2784f3a27a9095818ca080286e9038a02079106c041a13cf097b055d885a831801830332415150a581966194c891b45cba291c8924256c0aa0107a14be8ca6432d01894147e0659465f2171016ce2e5e0b7419660a922b9a177e8d9e46cfa19e00cf40dbf036b11a88200a17391ffc8c2e06eb037dc0e140e2a07370207912ae08ae0264245cc098884764603a14080bc227ae182e30ea155c2b3a08f4903d46eb837f80e6207420483240340b8a17320df486e81c570401481b023bd098886fa44ab90ca82dc065982d601708119e108911df18130801040045cda19491a7e0d9705d5a42e80c0c13d9136d0b9b432923ff90c0806050c350c4e0b2504c1467b869a861d236b919ee0dbb22f107340bb30ffe48960c3a8264245cc0c0417661ffe0dae436c233dc0cfc06b406bd97f784bb012b026242b382c24100108f28a5f45cda19491ffc97984533029a82f4617ca4205021d810ee043c075385f6d2fc28b9e05db8303ca514194928208678036e01931196c505e1ffc925c0be8850410cf00dab036e018690c988625282b065249ed219e01b7e0cab4931928285ff85d985cda47e11a368d1e468fa19e019ee067e06d581b701b340dc6064ba19312f748b9f24e90b9b432925ec90c080cb60655a31a80ebc2eae1736865247ff24f5c0c348605240f05c40b99047a46532295c0a580906432ca1c010ddc3a1e08008b9b47ff224ec093c0e97040784e8d23f08c27087f068e820022e6d2f2284040407817480ba859ca1736865247ff25d8c2ee0177c0bae218140c0c0b9f05d3018692db68dab46d7219e019ee0d17023922399089c5aae0800847947ff221dc08780ea70403010182a2016724308845889c84100108f28b9b432923ff90c08175c443b810f0100c04060a8804e48b3941001173685460202810200ba20ba72c930400423ca3ff9240c0472447325cdd089c089e0242012142a2016db430884dd408188424021284fc918d417424a8a219e00ca48ffe46df937687ff24d650c348678036b236b90cf40cf7034b045c009545cbe0ca496f94b8905ca42ca213d70655a1894b51c3ff91b2e10ba02692186920cc34fa08008479452fa2e6d1ffc8530093e84edc26a613230240252f0092008ba045d81031132e082b0a4f850541756861a4a068d9789ec02668b87c275c326411e514be8b9b432923ff92ca216f1433c0346c1a7e0d9706e501201175690ba05278124009240c1604dba32ad0bd8335a1ffc96d04b75059442de286780b55a303cb6d4297d0ca486ae036e029d90c98852823cf040045cda1949197616da433c01b700c988bb70a0a811442db6937509c82211820645a5cb07411e517368652468d836fc2d5684804655a2e78092049f20800847945cda5ae1276e0480422e01240117408bb092e05af90cf00cef0b55a1031173c082b29610652436e04d64192e864c432e148f852fa19492ca213d70655a5a8d0c4816ab433c01ab826b20a7645279472823ca297d1a360d3f06cb8120121740a4f267f0a5f432621b711b748dbb433c019e819ee0d1b037203578273229da08008b9b432923ff9101e04080b41a18100c0a0caa030d236ad1b5c8678067b836d81a2e0dbb023924fa864bc100117368bab49030365d0d988472433c019e8084808be022f021180db806a006db840a89f4c10011736965b42a30599508008b9b420483a9c1756920606cba4fd447341d64b07419490c9886dc46dd219e00cf40dbf0372032f8655c1d64b24c389d0e2886e80375037ec0e800e37084993a483320659823ca297d1b7e8dc6433c019f80d5c0d1f2bd90400423ca2e6d0ca496374205021dc08780ea705d5a49f01b2e8d9a433c033dc0db806e10903864c8200211e514be8b9b47ff25839151c16034567235990d688d6a46b5a19e019ee0cfa033f0346c1a5c0d3f06db035781b5c068c036f034dc08e488e6464ba227c09008a4f045d022ec09200a76431f2309824ec861a426704c1820022e6d0ca48ffe4206233bd237286780302018141b56186a08008a5f45cda1949151c0a8f02a403da82ac895844af6a18942a28867806df832ad0a5015f0051f0a7686af233dc1a2e46f60c4a57aa09008a4f14ed047943292577419568dbf46e3219e00cfc068a036e0347c08e49544192f0a5f47ff214a0184c0479452fa19491ffc95b1433c01a280d3206ae035e036ac0db80472453b21869192e8cce031b031ac182e04ce04cd013042b7a8cf7068f01a842b20120208f28fff034481a60118c896e0248013650d448584433f035dc57b411e51ffc8d1b0697034fc0900959f09eba1869262a8dae4248022e819ee102a44db225b90d34549a08f28a5f4ac8029d91abc8cf7068b81a681b760472464ba124024ec89b6426604c1823ca3ff91ffe099a04db21240110e0472468ba33dc1af40c170b090479452fa19491ffc864c436e236e91b768dbe4a06219e00cf40cf7033f0346c1a7e0dbf0360835781b5c0d1a02392227c09008a4f0248029d92aca0cab46130482030d44ee0329419491ffc9554032621b711b748dbb433c019e819ee0dbf0360836b81874907809dd8cab823ca19490c4a15250aa0a19e00d140dab036e011c920f00c974655a37190cfc0d1f0240222e81176523e08f28a5f432923ff91a360d2e069f836fc09008cab45278309820f08dae46d7a33dc19f40d17034d036ec1abe0472464ba29d90920127644db2265c260c11e514be86524a8a219e01b7e0cab4294041e11b5c8daf467b833e81a2e0d5f04732121453b41a288dec100121cc1032161c1ec217368b9e05cf817400ba205d20a03047982372047244732532c29d68400423ca1018117c045e0a5e2121429e2064c436e236e91b768678033d033dc1b7e06e406af11dd85cda1890176e148409eb8523c64bc100108f2840c4a3d021d810ee043c043d049f0189c065247ff23ffc0c9886dc46dd236ed0cf0067a067b8365c1b7e06b906bd036b821908cab460781869184e058442da0ae785cda3ff91ffe0bbb02ee04fed0c988dbb467b835e81b5c061a461382a68152e161208008406022e147286eb837f8849c373d1bac86e806eb8397c0e84420e1474276e08008479452fa479808e488e64227020a828e48a4f0248022e8117613d8293f064c493e134b89a48cab87ff252290c481484064ba523d184c061a46d5a36b90cf00cf70697034fc0d3404c124ed06524655a18f90dc0867a1b6f04004326251f91b7c882a033f1443836e236ed0cf00cf706df836b893a41931177e8dba433d0d9f823ca510428ec88ff2853147042288100127ba103208f2922309010400423ca297d28a2040c4a33a11f8125e11e611cd0479452fa194922f086dc46df219e00cfc06850697034fc0d600d1a0473211c514d404980a2421464974c3ff90ad0912b18750cef433ca19e00cf4068a06b301b700d62141f08e30a5f46df250f50cfc0a66068d08e6833d06b987ff22c1824a6912b0ad10dbb436f236f919ee0cfa033f036b81a6c0d6a068d0494c159c8471422201561205a93e6045f825b9094c45660800847948dc8488c23cc1250443b021dc0878127c283b0ace48bf0c9789ed819491ffc8dbf093184a0c655c5054272049c60ca48ffe4613042e921f432ae1a7e0d97085d09b6833c0dab836e236f90cf0067e068d834689fe4100108f2881602248112811fc0eea03bb136d88fa0480c23f0239a17368ffe45dd817700c98916118750678036e02c783264325d17b686dc433c06d18374a1ba837c413c028441530206411789f4418f864bc22f831f431385dfc100114be863802cd011c908e28a6604150449c816c4f6c677c19e0345419e00db845e2108e13660c123ffa14be8ffe4294030980c348dab46d7a19e019f40d1b06af847e053b428f824041898655c3ffc0d8206c802db05908653237ed0e0086e8037701d101d0e100d032ca16e033241949196c0cba163f065e163f065247ff2346d1a3e8678033f036ac0db80dc6030d21931184c065c195704880b2108ba09010906440f237f91bae375a201a151614be8a660497847e10d1c867a034301a80088840b6147e29da08f28a5f4527814c009008486197d0c161ffd061109c182e6d0ca48c974326217b018d404da469fa1a810cf0067a09aca1b808f3c297d0ca48ffe436e236ed0cf00cf7069f836fc1b5c09b6430d214a0182c32ae0ca48cef467b219e019ee06dc09aca1b848f544818238c2e6d26c485e9064ba1b711b7c8678033f0346c1a344d8223e8120308fc04728655a31a866b4124453b4227c0818845c09010b9b47ff236ac0db8061a42f48c9785cda19491ffc9348030d217a4183e0c974655a1b710cf036fe0ca48dab46d7219e019ee0dbf06dd832ad18d4325e092026da081888bb02270480820022e6d0ca48ffe431202edc177605de0991846f0262a9317020621094159c8d66435a235a90cf00cf7067d036fc1b5c06de2635065247ff233bd19ec8678067b836ac0db806e1030d2325d0ccc32ae0800840225ef065247ff24c110cf00d1b06df847e019568472468ba346919ee067e06d7036f80c348666192f065247ff21a281b5606dc023921869192e91f843330347d1956867e1b8d065247ff24b3025b812e9433c035981b5606dc02b422b390c348c97458312b6823ca297d1ffc8d1b0358047e009008491045d829d91abc8cf7035a1210852fa19491ffc84980227023990d148d17433c033dc1b7e0d5e06d7032ad14ec86690c350479452fa29a825848485048702399105c8d16433d0cff832923ff92546061a461d22c182560867806b301b70159c8c9742cd019980ab08cab4358a19e8370411e50ca48d1b035801b5009008614445d819980ab00c974567245e836f410011b5686d646d7219e00cf40cf7034e034f81a2e04c904732209c2684100108f28b9b45d5a365d1b3486ce433c033dc0cfc068a068f033ec23f011bc023922399113e120a09010c0f0326236e90cf40d3e0268a28fc52fc297d1ffc85280613127187ff2182430d440790c6c25ba1736865248d50ffe85cda3ff9136c8d3f4350219e00cf40dab036e01b300c34864c45db8bab857f0aea85cda1949176e0624092e0cab8613031ac66b4297d1ffc8528061301869136c8dab433c0d3f8635920787ff2309c160c18720800847945cda3ff923f011bc0239223992418867803580365c1b7e0bab491c236e91b7686de433d033dc19f406e406af035a890b410011736865247ff2325d0c988bb705dd8189019568c260635818691b5c8cf7035a015a1159c8b060212855883700cab85cda19491ffc8d1b468f2347d0cf00cf7033f036ac0db80d9a06e311ac88ee812011176045c0206220ac0ad08ace4583055886270bab82002474d08b804510819099a136d062519570ffe48f3218440ca48ffe43452345d1a348678067b819f81b7e0dae06df11eb823ca297d0930092f0901065247ff2346d1a3e8678033f036ac0db80dc6030d2325d0c988c6a065b0cab85cda1a2922ca8b9b468d246950cfc0bb706df064c823ca297d0ca48ffe42428121814ec85280655a189088ac100117368ffe4345035980db80c9743262470919ee06b206cd02ead17760568456722c188bfc11e514be8d1e024021260113e239a0800885e0218840c85cda19491ffc8cef467b233ed0cf00cf7033f036ac0db806e103670193117568bb7031201869184c32ae21a619661736865247ff21a291a2e8d1a433c033dc0cfc0d9706df836b81b7c0bab430d21931184c062419570cf71b350479452fa19491a360dbf0240232ad09300a3e0294011c914ec8d17467b8d5e833c033dc1b2e0dbf06d710d58212816682ac417390bc845de0d188cfa1ad50bab4627064c85e5866484d304ca852fa45a87ff41739099085f009890400467b01a68219a103216d41226113e120209c03ada19ee36ee194c85b80663057685d5a19e06cbc14a0655c1869224c36ee18dc2eae08008cf6068b81031117c11c6152e2eae0b520866064ba4550260c33e869b434d919f41b7a229c36ea0cf01b720db886780d55067a0d8305f4131d0c1b0cc9054e02ad0569834d04c086eb837f848342e690b7044921bae37de194c8dcf46eb21ba01bae0e5f03a10443c8864173917bc05ee0ce10ca646fda1c010dd006ee071b0397c1d0e054545cd217310b704442159e8dae467b86b485d5a182061d413044b7433dc6d7441944834171032cc11e9194c8dfe038e01cc40e84110c448321731125605c602a2a331c32cc1c702a2c303c65f42b3d09808d6b433f0d37866f865982e6216e00b8c19660e62074208068b9a82e721cd00e7c05d9464fa2f78328c297d0ca48ffe483c042ec61d419e80d40136613548bca134f0d9a467b86e183740e5f8200a397d20e686e80435021b8864c1710185416020ca48ca647ff23078184c05804655a17100cb419661736865247ff233bd21b842da1736865247ff2346d21528678030201814823417390bc00bc70ca3052809b31078219104650297049682002401423cc33dc67b4420832842b782b64257c26041ba839841ba838a41ba01b9e207a173686524861218142174907c19570a5f45cda19491ffc8c36430e2181019cc32ae1736865247ff2181484bc297d1736865247ff233bd19ec8cfb433c033dc0cfc0dab037081b3884e4297d1736865247ff2346d1a3c8d1f433c033dc0cfc0dab06cd0371820f00cab4673041f00c38861117571082098b05c502dc8906823d21268126e241a1bf68dfe43740375c1cf4073408410651837d237dd0dd00dd703a001cc4201a17320b9c860105ff05d9823ca194911fc32ae14be8ffe46730303c61d4297d1ffc86720613061c8457881e82e72397d0e6286e806eb8373c1ccc0df703850176508f08bfe082f898f833d06d683740dfb820621b390cfc33ee0cf006dc192f040142e7212f00be0081e420e04c8848b8b9a85ff898f83740375c1b9e0df7040f22338477c10051bee070a0825a11e10838131208028dd606fb8207908cc23be1b5630da178c131214be8ffe450f017f0260c297d0a3c0a1614ed040146eb037dc11de84784233022b840f411e90e108e164374037681bf606fc048321190477c297d1ffc84e009b10a5f4294101e852fa19491ffc84e1080e028e81956899e4264a14a080ec3ff9184c26de14be8ffe460b028fc269425d840f42e6d1ffc89b7430882ead0c12134a14be852502988272c4ed44010653410051bac0712071502079139c08ae13cf100208190cea033b0659867b233dc1a3c1202

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18121 22216 == pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18121 22216 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 24 (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scIncC 3 1 (by decide))⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 4 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 4 2 (by decide))⟩⟩, ⟨(sz.scPropC 4 2 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scIncC 5 3 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scIncC 6 3 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 7 3 (by decide))⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 9 4 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩, ⟨(sz.scPropC 10 4 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨(sz.scCapC 19 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 85, 90, 144, 169, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b72 b84 b96 b103
