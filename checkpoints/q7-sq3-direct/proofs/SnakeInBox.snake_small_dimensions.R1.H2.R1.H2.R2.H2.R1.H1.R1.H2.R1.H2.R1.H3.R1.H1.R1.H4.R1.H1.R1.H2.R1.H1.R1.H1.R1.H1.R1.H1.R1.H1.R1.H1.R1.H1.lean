import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 1275125763)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 95118293049477)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 44531361898505) (.fork (leaf 44532435656719) (leaf 18143082815497)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57728185999399) (leaf 57728185999397))) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917))) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307581975) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 1646665) (leaf 99135164195684672269221896)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107668906183)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59928820162629)))) (.fork (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 51132727140365))) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 51133264076883) (.fork (leaf 48933972369477) (leaf 64327672045651)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 65427317907527) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653084887) (leaf 122609976533143)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 123710025113761) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 131407277777123) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 132507192074417) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 2023543))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 136905775554777)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))) (.fork (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4309255)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 4227389)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4227457) (.fork (leaf 4325761) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4424113) (leaf 4489649)) (.fork (leaf 4506033) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4473319) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38790381618))))) (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39864483934)))) (.fork (.fork (leaf 5046837) (.fork (leaf 5128809) (leaf 42149421623))) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669)))))) (.fork (.fork (.fork (.fork (leaf 5309055) (leaf 44162933309)) (.fork (leaf 5390985) (.fork (leaf 44968337983) (leaf 5571231)))) (.fork (.fork (leaf 5653161) (.fork (leaf 46444913219) (leaf 5735091))) (.fork (leaf 5751477) (.fork (leaf 5817021) (leaf 5833407))))) (.fork (.fork (.fork (leaf 48458424905) (.fork (leaf 48592659017) (leaf 49263829579))) (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6021709)))) (.fork (.fork (leaf 6177513) (.fork (leaf 6103631) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe651c326a19495c9ae0e76073b83abc1dee0f7e07cf64e887ff19470c9a80e7e073f83adc1dfc0f8607d3e51587ff03ffc0f628f6b7269b935d09c3913a1ffc0fff327401f880eb80eff03db03e1c0fa80fba07dd81f690ed884a9051f21548c9aa89c7053301968196e55da471fa1c810e4287224723216440d8006c206c3836280d8c5e4c46d3037bc1c14070806fd838a81b0c0e1b037e036c8159d78121ffe64d344e51935c139604e10533814d00a620f2e47d903ed81f3e076a6da8a2b38bcbf7932c9a68cbbc8af0ffebe9f1636c89d0a3e72611933d138f913a147c8fff076b01da00ec20eca07450393c1db4076a43b3032ec138f7d52147c862e47ff8154808e409c7322fa296c0a600a6605350f40919760cb3065b03ec81f660fb607db839d81cee0eaf03ac03bdc0ef807b103d903df81efe0f9e07cf819011c7e87204390a1c891c8c86c003610361c1b1406c606d981bb01c140e260715837381bf60d86070d8371c0df80db2083401544c910de5fbc690401447d228f916bc8fff02a903cb9ab748ace0b81a2c7c17f60b3e20400181908248bda32330265c1e2e85f444df221d8173405ce044581245117e04f1079fa2868096004d259948684847d22d790be255c605c3a12451116e26ebcece4573229a1ce01ce6075603b4347dab6ad77bd0e520e560747e0fab14c21cc41ccc0e9e2d6a8eca851f211c81296042e051f23ff81ffe6435073f03adc1dfc0f6b07c303e9c0fb4e43b45330f4090a015d0a147ce298429895d090a0035f8b0c30400423e23ffcc840880a04058219c086804840485039d90e780740044da32ecc2468cd744e5832f80e58b328a6ed047c451f216b918b68fff31f822da816d605b602f3018d018d40e7b075901d681df607b403e081f480fbc0fb2465d98a6114ce09ca04e583cbd0f1889fe043b0b4d1159c0acf02b40f4fdc7500584058d03efd1f2cd6e2296d2226d197c087f0220833a8abb6dd821ffe63e907db03abc1dee07b107bf4e578200211f1147c85ae465d98bc0c798895604ab812b00e8c0ee702da18a61139409cb03b823b79c1e8219a443b019f919fc8cbe0330033a8c1c28d0a0220e0f98200228f90b5ce33f429b029b814de05380539039ac0ea00752077703d5c1eb40f7a03e001f101f140806020218a6114ce052c052f014c4139409cb0793a3c3d13fc087631d303e3915ac0ab602a401641df0411f1147c8b5e462da1548189e0ad631a1a2b3c0ad03be042c202c5c16340f76597298570c3460f4a42432401919d68cef465f0198019940cd70338819f80d080d27069d035ac1a9406ba044da11d911d6b32c19b7010f884ec08af046503ceda654052a431b232580c3c057e4314216800c1c057205db02acd17b4099e10cd225d8c6ba8551437d237d91bee86c003610361c1c5632e7470d82dccf3b4100516bc862e71a30cb9d0d8406c106ed038680e400e470278a2e1d0c80864a425c0cba5082489464547836e915948d8a1bfd0bf61c4db6b44605564140fd2ddd242c22c7c8200211f1147ce33244530229c120c0eba314c2272cab5c89fe199508e7851f2f380c53089ca04e598c78c646574d04ff18c94abac0f1e076fe31a830481e07186428f90a0055e5430481e07180c28f91f7c0f1a6af355d6851f38c04ae9a09fe318615758b0ee874a078b03c380f10545c056b81642d69c1d780f700f8b03eb01e391e66e1f947e3a1610163637871f350a3e4280157950e84075e03dc03e2c0fac0f3370fca161015ac5dd24567815a0c3d05a721f35047c462da2c9c0b280b2a0595831ac1ce60eaa03ab03bc80ef407b003de03dec0fa20faa07d5823f8090262ce45338272813960f2b6ad0a1e292fd408762d1c0d1e408a2d37102b44a469b6918a990b080ad70200216b90b200b1a07d7a1f21b4705205290081e29c5528acf1b5f0de6068cc5c420795b8ab5197c068103520401909940468290402bf915fe85d60210e0e18200219c411d6846877cd045069040eec979d584950ad05371163b0b1a8c53a0faf69bbb364f07b4eba008a2887603c522edb07b428f90b5c8c5b47ff1887916d605b602f302f38179e05e802f481cf01cf60eb203ad03bec0f6807c103e903ee90fbc05b23110211c81296627742c2184950b120b0f07dfb62407cb589901f7e842e1b690e790c4ce0ad71bb796b4db1202c7607cb3364cbb663d761f258f2f8567015a0bed16b4e147c8c4f02801888d159c0acf02b416b4d6f3036be058d0d1981f2c842e2b711893d197c0671296d223ad08d0f25a0800847c432f033a81a1e0d2f2fae219c90cc00d3b311c8121908740b36044dacb741566878c453d97108080c887f1e5f0401423e223ecc450843e02208d8ad10fc09370797a2098151625a705fd810491e9e97d76dbb089b710f821d81e5edc420f19042e2b71105c30f7d6b5476b4b20851f416b918b68ffe30e722db816de06090305030580e800742075d01d780f0207b807c581f581f7c0b66031901f85c40a858430fc95b5476d588081db4da39adab0a3e44a5987e5c3fa05901f8f0a3e462781400085d87dabbbc8ace02b45ad3ab71105c015ac61e707cd387a10ad0045142282f92c2fee043a1afe0e861b15c2c6ad69c3ffc15b65a6f2faeae0781e6685680475b6b4d0ce2b7981b5f032f868cc0d2f035203558b8840580457fa1e39151685a4443b021f844dc1001147c85ae47ff1848d0a6c0a6e0537814e014e405b8039a039ac0ea00752077703d681ef407c007c323e28100c040402d882d9cc266613c4627984f508e4094b028018541159c0acf02b416b4d6f3036be058d0d1981eecbcdbc3390a3e445982cd8143c05745ad5acb0c6a3c11f1c2b8615f080321219197c0cef466b819c40d080d27069d035ac1994332c023b223ad0d740f3b42348cdb81e94850130c0221d87972e15d2e210f27851f2316d0c5c889b5afe3857584ec052a6995014300c6c8c96030f018a10c1c057205db02acd17b406084715a1c591c5e86c00361036281c7e0e47037a019010c948a6b428e5577845982cda901d735c23e4316d119c3d614475a2d180ce28672465f019801ade0d462e658636b09f02b5cbba487e95d1d8d198c280294a5b5f02c68b8840f0f443b0f36cc27ebd5f08a33cdbb24758c308a3085eb1155a4ec2490f8e709c01d990b258492147c847204a58f36c0b2184ae147c85843092211c81296612607c72f36cb256b9e4056702b3c0ad0f4fe0b120ad7b5a756d50ecd040042d723ff8c1b684aa04ab0255c09580729072b01d181d1e077403bb03bcc1df40efe43c002b5cc21460fb451f227f813fe5879c1f90584307e3838919fc866006850b1d858d41068307b0e7b51dbc8bda043b04d0ab6a8761b07c16b543b0cf314243428f9129783d6b5a418220a9183c6159e042e1e6b60e2823e36b4d16340eef4217183890cfc8680465f0331c19d40ce7023b223ad1166e87e085c866a147c8ffe0687835981366da09136d0400423e228f91ffc60aa44330219c0868086b039301ca80e640e6a0739039e81cfc8741056b982e8c1828acf28b8b3749a3d6894b021741b7ad69a28f9a3d6859004a583a1d2fd4227e0ad060ab0743b82cd0b244d94442f0e4f842f8f33d0cd88660069d8b1d858d44d9367f7085f79b50400423e23ff8c0b8845204530229c08a80e4e074701d380ea20eab075983add1d766061056b828f9c0d0894b30360ef81c0ce0ebf45e592e04b0d489f702170b80dab5c86714339233996f680cbe0330019880d480d46066d0d1e41d2cbb8a1e48af611b2628b5a46c3838ad166605a0071d81b00c0480ea7458582ba915fe860e061d862a842f0db4811ceb5f60ce356d51d150a3e6d682252c0a000b0e199508ea851f346cda2e4894b02802e02851f22d790c5c8ffe2faa211c81296602b42e08305c0c180c7a063d83a181d7c0b7603f122b5c147ce04642c217d79bb3c28f9c0868bcbc0810a3e701f818a8abcc1f92080288fa42a901c711c748e3b438f21b000d840d8706c501b580dec070a0717037cc68cc0b5a45adb18ec607d7de8bbbc8ace0567815a0b59055e7c039070c071f8de3d1c5e8d8a070b02d69b0e82d6e080288fa45af218b91ffc5ffd42088395c0e900eeb077b03bfd08120b770783ab1d858d40bcb0607a18216278cb8102fe0323c618806404efc238fd121c0b4e0360387b847d218b9bef6c85f2ff4a2cb80fb0bc5a5a0622f2c0a640e164805a3628085c0bf6071795758224ab40e1e2d0401447d222388b908bcb2feb22478101e0816156e0aae491a0843204fb814c8710a5f24421715ab8737c23e9147c862e6fcd214240a140a17074f8122418e609fe02171575873c80f0e641321410bf7439432fe097ec2fcf42d791bde8df243600361c0e180e2e7aa3040145af22a38151e25134360035fc0e1804125c9c0b878200a1548153c8a9a42a0029fcbf4286c006bf81be81bf4070c020921544108c78da0d940dbb03721bbb87af2e154161638231e4d0401447d228f9111c3be0556e0aae4081008170487810b813fc043221b4b61b0153cb885052b828184a269875054701d510d800b0b1c1183a5d17f63b8a0cdb215885ad410bac30c28f90b085f766faf48b0afabb69dcbebe5f681bb4016400ec0074403dd01f6078ba8ad71a332e8eeee942b386edeb76802c801d800e8807ba03ec0de61a33428f90a017d56708f719a0800847c4475a11d91167678a6bf0d5e0021756eb87ff17c0cbe9a0e7f03ae01db10b235bb2be105f226f8c17c6cbc988ace0567815a087d45f42439b59bcaf86a12a431185f3c473383a7eb6ac28f913fe5f242b6aa3a5d30848bfb02810281c1d36874c431002ed85e74ded303562356d0ea88cbe03310184816140d6b06b95f068200a633447d57c24bc988ace056790fa8be305f19474303afaef8d217ef8bc395ef49423e9be1a84a90c461172114140bcb2ba59560d123d23421d160769076581ca1df0415a2f2641610be0b717a66dc18a2159c55ba5b4f09ae2f4037bf90b080ad7b8bd0401447d37931159c0acf02b417b191036040e040f010d810dc086f021c02478123e073e07430203c102c0488048b01ca109522adc0d5197b840e888bcb91a10a3e44ff97b1dbd9484290bf517b3cbda05ed342fe17b54b7d2396a7cf4bb1c7b130c0f4805a2ce906f410e99bb4179020d085e208928ec6d0fbce215b7b8970120d15e7b1cdf5e922f5f83a2c1db60ed7076701da61c1c100511f485520447012a4adaa84100455022ac1236048e075b03af80810081704878122836e6c1c00715a1c591c5ca0de426601b000d840d87036601be81bf4070c06cb01b50088c05510834010f0951e88f35c4d84d74141404291cb417a46ad6c1d22ef84100511f484a92b6aa10401236048e075b03af836e68e2f506f236281c2c0b5b459d179ec3aa43ff81cfe075c03b6379eab7642c2ad6743ff80b08058e2ec2b5f887ff03ffc1f640fb303ed23ed81f6e0e76073b83abc0eb00ef703be01ec40f640f7e07bf83e781f3e5e5247ff9793508e5797ab5d8b69e592086644665035781ffe5acc05db0bce80fb8ada7050514ec5c9050d816bc8ddee433b2cceeaeb410b83b543ff81ffe5ded055b178bc1f6607da47db03edc0eb0077c03d903dfc1f3e076a6ad9178d05e7407dc450516b30b84653b105e5b9208533029a886a487216d661843851f23ff80aa45e0303f101d701dfe07b607c381f501f76076c42549585914cc3d026aed21968196e09ff071fa1c810e428722472335d09b59806c003610361c1b1406c602148a4a41b4c0def070501c201bf60e2a06c301bf01b640551adfd08fa465d977e11236048e075b03af8a6ea3d1d43f4b708ee34d77c4adaa0ed7076582b580fd2dc23bac356d51db756d50ec50ad7b8470bb682ed0401447d23ff81ffe081b02070247c1cee873e073fa3a1819760ab6056b1708ecb6c28f912965dcf462781400bbae8742ab755da76ee8a29981976042eae855d900fd355a02d663d37851f216b91ffc0fff1e81176bd0c1207b807df016c016cc07e147db376d5139409cb0799a1e39085c09fe043b0c50d19b4866203580f5642f0410b815ad76c6161e053c7ae907e9455b59af87ff03ffcbb500e7f03db01f50bb001f6abb4c042eb0d3062e6ed0a31e818f60e86b271545b021715758bb2cdd7e2d6601fa5bb305a77bb2709cb2ba6ac7c8b80169dc156c5acc03f4b36eacd7c3ff8bad807e103db03e180fa80f326ec22d7e11ffc0b1a2d6707cc851f35bb112965d6e2c30a2179e8ec28f9b48a55d51a3cb4e00abac0cd7466da32f8198e0cea0340835bc1a5604ca04ff594582171691579d42ad8ba5a8adb2eae9708cbabe0766076d83b5c1d965c5e2cf0a217d631c12a40b1d560e08008a3e42d72252cbaa28a6e053783de81e4e842e29c501526e9dc10b8797e5d372ea22272cba92b3e5058d2c7caaeb156b51e1c0f16058dd938ae9d16b20ba7e37642ca659e199f2974e47c960796058d2c1c858d593d851f21402b7143ccd7c968cd7466d232f80cc4065e06750339889f228fa147cdcfd45338272cb846847204a597454085c5d1c47cd23ccd0f1cbe4b44ff0d615143cd97e797e5d1803c4abceaaeb4bce8abac5c5f2e010400451f216b90a6c0a6e0537814e014e40eee07ad03de80f8007c407c50201808080f764793af36c13fc588a1e9fa1640b9c43e3a080085ae6e64a29b814de0538053903de80f880806020203dd91e4edcee2e578766851f211c812965ce8442f14e29cc8428f95838859007c72140079b65cdc466d3630d0cc408ce067308eb823e277e408a2843a043b01219200c8cef465f033280d220d270351035ac0d74336e2d26a1668183c2b9e147c85ae462db72b50fac05b0062f83e691e66dcb044a5972e05838859007e3a1400b58ce08e147c853c042f0db487c96b65f6d1f22879ac2c3b6909525c5eab0708fa6e412251c14b40a5f0299012a4129c04a82e4e03b6c1dae0762076701da41d96379809235c8d6a2d972590f348f9b6d66b767ad64156e89160376442170db48b26e39a91c118f36ac9e96b2058c6d4b719f2952dc10bc59e16aeb03c99b8be3d7ab8e88eeb03bf01e080ee287786e3b81d89ab0685922d670f07ad6316785b4e522c20c5cdc6b431e01e691f36dc6c46278dd32c9ed6b383f256b20b8d155ee10bf6786ab642f3a6e99381e2b710d89811d684505b1396518338d4e02d14d47acb49c059002c882c685b4ed21e5e4c146cca3ec5a39076d83b5c1dac0eca03b101ca01d9c076907659710d7476346619c6168e01d8cb6beb8855ace1d8f062e42a902fecb860870c470d2386d0d8006c206c3838ac1bf60df703908f245181c8551054bd9e48200a23e90aa410681ec1368111c5686c0037d037e80aa240801bb53be587ff8138414ce052c052f014c4139409cb2e0a170351ce4073a075703e7db5a81da61ffe0734073581d481efc87666d2755838200a23e9147c8fff2da8a206c081c081e0433010d810dc0438048f039381ccc0e73073ba39ec0e7c074207430203c102c0488048b01ca10e5c8e5a443b03f290fd885912de9a27fc671817ea179d228f90d588d5b59d4232f80cc4094a050f01a101a4e0d7229d9889b86d3037bc0e1008f745ada2bb816740a9f50fb906882d722d7918b687446ba6a10a45920865e465fa1985198c866445e5832f80cc006620663833288fee06840346034e80d680688069b835c81a2e0d5e047b223dd115e5b524567811280aa00fcb43f423f6d1fbc87f043f936e341cdedb656dc1a1b000fec8dfa038001c301fde9da81c4d82b681fe48b8743fd217101fec8ff705b923fe80fd4897a26ba83f590c6c856e056f02f78559c28f915b608c6072f227ec09600a1a04ed2134986c849ea0b5c8b5e462db6d950d8006d006eb037e80e185b5c4ed40e26c1fcc847145c3a3f9d09e405c407f50273c16e48fcf44bd135d409d086365a1e219041c768d87b55305520367038280e10071c023222d6d18b48c2e167f05ae45af236fc1bf4070c1c4d82e1d130c05c409590fceaae1adbe87ff96d28b68c8741075f03eddb5a83b6e1ffe077c43b121645a3143ffcb6525b3b439301cc81cd40e76473d0393d1d0e859224690fff2d9883ecc0eb007b207bf81f710ed4ada705e5c27082a40b69cb65ad74b1d175583076b83b381d976b4e1ffe5b23439e01d681f64dad41dad0401447d23ffc0a905ade2d7d2104008a4091b074f01d580eb08eb603af0f2601d168e976547a36991b4e86d446d521b000d840d8706c501c301c4e070a0717037cc20d00b5b549a240b0675c8429054d229fc0ea88b0ab5510fff2d7b23ecdb5aa3b5e1ffe5ae807db03abc0f620f9e07972ce30147cd4b0b0d30fff02c202c7cb59c1f2ab5a05ad5076d01da01d940ece076583b1db5a68584b5ad0fff039301cc81cd40e76473d0393da3d756deb59b487a09520591ab070ab677c12c71181f50181c570e8a68d9d6d5aabc8ce32d5443ff81ffe056902b507da87ff169cc7ddc1001147c894b0216010a8080c865e465fa1985197c066003310335c0cf00d3a0358833d80d100d67033b034181a6e05501b250f331ab92365b426502339b2bc154a87741001147cda8445230292c0a52336e6d04035bd0d708d7246b9a1ae9197c066003310331c19940cd7033c01a201a940d6703308341c19de5a880203368d910fe04ca443b089b823e221cc113684416edb5a7544cd021d8ade00a3e44ff85fa85e74b3a858a1a2528159c5306b0d30fff1ea18fb3a90fa2b3ed36432edaf0428f91296050070470a3e44a58db49c11c5fa85e7486ac465f019e01a7406b10200228f91ffc2f3a42ef0356d1abcb3a84331033281294043a059b034dc0cc8089b42a8021fc080c8a7b045d02acd7eb02f7e0b221d9a147c8c5b431b228cc0c3c052a431421848288c11f10d588d5b5a03a32f80cc4043a434d0ffe03362f9290cc006b217bf05911db5099a043b53738200216b918b68ffe043f9683d136e8baa041f810840bf08c9f064d858182d72f92d19ae866c465f019800cbc06810687834d81acc06b2026501540b42a887f2d07a2ea816e48a7aaf41040042d723ff8080ca66e053dbe50851f216b91ffc09b644d9a2e98146617e2147c852919b7367960b84100511f485521e48af6111b0e0e2b438b238cc0d8006c2037d037e81c7e06da06e50391c0aa2409120400dda808248491604c0ab390be4059e032521359125e89db187531411adf05f20907bc479abc8486851f23ffcb35e894704a5814a06bc8bcbf0675233b9197c0cc7069d01a700aa059c007db039dc0eb0077c07bf83e7c0ed4b6be156e04164a7620bb620bb22a7d0c108876053bbc1cabcf366f5aeb81d8ab36766ee1d4d66ba11f4d9b6424701d7867caf476ab062c7c476d34088200a23e91036091fb2db0bb6b35b56d51d9d0a3e6cb4966a4138f61a611f48a3e45af218b9b3128b2e02cc01ce81dec07be1a0621c210e128e16436001b081b14070c0703838bc79120c0f430421e5917ec0bda02710f92d170ebe4a45cd0e63963e458d8797e5985475330b78200b652d1036040e2cb70d020147cd96d6cb915758901ec8d06c3712b740a080a06039723979b2941cc2161c56e20228aee6de4b4db480e5084a90c6b226b8eb8428f91ffe074203af01e041f1607d607db2f10c73daac6a163b03ccd17b40c0f5306813887c96d38005fb017f07cf40cd758cea1e39197c0b33043b034d8a85cd0226dd4d02163e47dd412ee0a2e2084a19a865f362b82d7222187b56ac9a05d30b2a116e485c6b0cf062e4304831e818f607de2a2e3d1d85af22e180e6c0f5b03e101f1aba1cdf6868cc100b45ada2fe817eee9e2080085ae4537029bc1cd60f5a07bd01012c4c4f358b208847c451f2316d10ec0451466ba19b119b68cbe03300331c19d40d3e06b7833c81a760d2b1e5302abd0ab0bc3e1e4e818d9758c8926050f135f90ca10d8a0b13622ab17258e142c40deadb1fc88ceb1870a3e5d0f2114108a2ba1d4675a33bd0884043a065f0198019943bb8067b81a441a4e0d6b067d81ae86658336e025b0263d098089e704f3018a10a548c1e0a230a3e462da2c386f56846904671630c743c84515d0ea33ad19de843a065f0198019943bb803370349c1a7406a80358834980d7404766c49a22f918bc050e051b4362823e2335d0cd88cda465f019800cc41006469d83399eae411f1147c8c5b44431570908a08cd743362336919b68cbe033001988198e0d3e06b7833781a760ce606958157966dc0bef031b2f0f9087410066ae7812680a5488eb5701a143aaf0c28f9138e09fe1e8ea161ac4543ff81ffe0bdf78810ad626d3ab1a858ec05fc26c98c0f823e215251a648d33434d34e28197c06620663819a819d40cda06738e87808a088eb449908878783216483b0c28f9ab5a89c61e3f08fa431722ce81676064045a7849182548e790394412a473c83a2e970356961ffe0fb686c10a3e462db573d1466043a1e26063687ff01f840fc40e7f03ae03bfc0f6c0f8703ea03ee81f760fc66b4cb5e7c0ed896362c26a28f90a6409feae850401423e23ff8af428ace082b04194529823ce1b6908f51ae84d6ef02988295c0a5c0a06028201ea50f4284692c0b960991074097b2befa10490d588d5a46ada1060197c0660033102a690ce20668033b02a1abe1411f1147cd7e70841219790cc88cbe0665019c41abc2e0344590121909300a2fb01704014413021cc12cc045a02092b80d151e0672454d2198014eef57a080288fa42d723ff80ce2067e1701a22bc116e045a03e62420963688cbf438421c250cc006c00361034780dac0700037b0381c7a6c0491456d02dc9167609670579a15e9131e841804bb959d07994100119d48676465f019880ce20661234bae038200a11f10b5c8b5e441d025ec08248418020b02a69150c0a8e140c82e1d0b880b72462315eacaf7e04f64347234790d208cbe03300331c0ce20ceb03348b80d084488b24a97047c451f23ff8145c0a2f079928c50af64843e1b7d2226d0cd0843a789b062e51dc019010e4086c203700373aae24335d19b48cbe033101a3819cc0cff04f5ab80d13ac866a797ef47a1714f92a08e55b56147c8ffe04a38252c149c05281af2219d90cc40d5b2bc815d091f8c8a0a0ed90401447d22ad8aed28ace02b415dbdaea0575c2bbe9560d115408ab048d812381d6c0ebe03b022f2e6c5c100511f4881e048f0247c0e7c0e860407812200e88d74d45e58282813970da61db60ecb076b83b380ed2076291ed575e076d03b581db60ecb076b83b380e50076903b103a2de9e55d40aeb48e5703a4558382a4023e90ad257532ac1a246c091cf476ae9a9a3644e59b66873d81d680f8355ce0e8455d61cb508fa448d812381d6c07606547a2b5c17971fde9b243e3e1ffc0fff03f081f881cfe075c077f83dac0f6c0f8607c383e9c0fa80fba07dd81f69ae4e8584051f23ff86bf0d72a44a5816443b643ff80b2256eb0ed90a3e47ff01548adb6d6f2453501968196e55da471fa1c810e428722472321b000d840d8706c501b181b4c0def070501c201bf60e2a06c30386c0df80db202a895c1509c405282b0a0f32851f23ff8a43e8ace2b7f01db11297579208028b5e482c957e411eea3d46af701049151e3cd90565a2eb83004cd04abc95bb2159f487e0802d6ea42a324d787ff56d69e78af3a82a902d2816b48708436001be81bf405513b510cd7466d232f80cc4065e06750339aaf1c3ff87a040fc66b4cb5b500ed884a9ab070a3e47ff0252cad340f32427115af114ce0bb607ff02ad80ad256c346c3838ec18b4d6b00c59070a039082d6916b685a605a7141261b8c2ed8ad5856b746c3815a6adcc3ff81c760c5a43162f495159c0acf2b5681f311616e08ea6f2f46a16bc862e42a90297c09503466436b21b610d800d8a036501b901c4c071c06e38316909985638731704e4ad2b0a3e47ff152d5138c3c6e147c89c72a5aaf49508028ffe056702b3c58ec2c7911e715940acd234662adca41581b0e23d446f7038ec18b4d67444130106021048a9a432f22a38197c4ca803e622c2c792d4b6a08028b5e420922a3c15348b9e05c3aa2dd17fc061619fe31b487ff01b591b5e8db243600361c0d8c071c0723031690c58bd1a03e622c2ca4023c961c0f0226da5b4b6a90475a32f86c5686725e22bd1782002100516bc862e42a9020e808045637452f8d1990dac8daf43600361c0dc80e26038e0361818b4a3d44209220bc082c04d645cd55d78200a16b916bc8ffe2adca41581b0e23d44209238ec08300c5a454d22a18151c4ca805c3a11a00f9885c4061582c2c46283cf10475a66b016e486714f6a225f8197c04921b15bcf687ff1560c3b643ff80aa43d02465b957691c7e87204390a1c891c8c86c003610361c1b1406c606d3037bc1c14070806fd836181c3606fc06d901544abce076c4200a2d790ad2105911ea223ddabdc0412604022a3cabc4b1d611f48552045f8118809228b3f05a70b57851f21400085c40d45e750b0e79d105cc15370588117d0a3e47ff016446bf085000ed90a1e090d062e432d032dc3204322c5f3c266a9bb4343d0d108cbe03300335c19d7572a08f88a3e4291028c82f5611426bc8e87a147c89c6043b089f845f821dc497c261c4dfc2219e6642aed1a7c8d3f465f0198019ae0ceb1af20450aad92f3a847d356b031745c0d1b0e55b344e592349e4cc5df86af2f2fd19940664592153760e9353761e3f0daf038501c8416b48b5b5e01a1289e025177d1b0e0e1b071dd59c87d5537785df83f1c1f5e0f73a8b70b5e462d218b1ab10559105ad22d6d86e28e3f4360038adc35418b90e108e164360036281c7e0e2f03202322c304418b9194e0ca605ad24020607c3ff8156c557347ad81f081f0e87c6056b557aaa2dac7c85db30b782b4152dd9f2c23e90c5c86d6071f9049851f22d790c5c8ffe2a5f217080c120c170306030681836063c063d031ec1d76078007b783e281f5607de05bb02de818de07e2456b0271caa5089f7029882828140e050203f221e890f54840145db0bce90d588d5b46af232f80cc40cca06b5819d81ae406641af20cdb85920553246c3836181be41059054fa2a79151e06200209215001f368b0a03090628847d236bc0e140e2e05ad2f224169c079a4248a12499b5c23e90aa454da6a7e224380924550405ad22d6d1676092b2a87a10a420b2843106bfa1b001bd60def02a102ed85e748a9a59d406845289c40883d5c08f746d321b000da00bb6054f2158439b889cb29a30708438521b001b0e0d7f036a037c820b27c6e11f485522a7222d3816b48708438521b001b0e0d7f06df81bb80df40dfa036a037c8215c905902a88127867108aca45fd874e8847c23e909229ed4436b236bd0d800d8706f78361820b27b160aa407e46519a2f2c18ae89cb038e238ed0e3c8e3e5ea101b001b0e0d8a0363035fc0dac06e2037d037e80e140df306d5841640998055105ada7c6ce5f43ff8a95e0eff03db01f501f760569a9670d5e5e60bcbf87ff14dd878dca53020ca0bb6a0dd094a66ed0401423e228f916bc8ad62a2d212a812b604ae074703ba81dd60eee03bd03bd81df6077e03c08102408180b771a312712013ee0531052b82828140e050204e383c1d0ee48ee66a2e0f475a8ce07714517025dca8f48429044d0b2413bd2865e4330a1260197c06620693819d81ae44148090d54720fc802ed85e748c0f46ad2356d17d503fa147c867e467fa32f80cc40cea06b7834a894d8336e20a3b3cd85fd866b0137686e646e721b000d84070805ad22d6d0b4ccba60ad0085f74170a3e44e38100508f88a3e45af218b9a716856829d0a26b8a7cc8429044d01128a80685ea05eb02f5c0c7c0c7e075983be81ece07c003e8816e80b780638063b0d7815920852c0298832fd0cc2902203300198819ec06762a0921680169c0b4a0f5707b143da884920f8da12191b4c8da7436a228c80d8006c206c3824e91b7e06ee038d01bd81c5c12dc046b87b1d181487a8440702f2c130c5aa6080288fa444702d690e10870a43600361c0d980dfa0857215910acc884e024f0446847d218b9a76253e21e9fa1424142e0489048b831cca7ec1846450553a88200a15480a6209cb0b81a361c1bee06fe038301c280e28055105ada2cfd3ce41e80675d48c429d894f787a7eb40c4ba7a1c290a62610e11f4862e42480282c0a12050a050b81d380ee80f5a03d801ed00f700489048b831cca78e07ba450502f2c904c89cb29bb2c93851f2313c13fe53a842988272c5e74ac9343562356d67508876065f0198812940a1e03420349c1ae4131259b7109d8295438ad1c5c86c006c3835fc0e180df2082c841a11ea445c4308c8b5a45ada281c0a040b4a380d08fa61f50684422e2174f05ad22d6d7a7e98464c53212241e4c8a07082ca11e023608d8b46c381b181c5c0e1e08343c89a9c087e9823e234c91a668cbe0331033a819b435e40efc96a282a42c7c869d234ed197c06600675019b06bc8f92e1c7e90f96369078a443b519387ff02b583ae416100ad34dbe1ffc0ad61f4f0400423e228f9a39c51f729b2a10d00b220e4f44a5c1b7851f34870a440467404ff94884a43ed2cf290f34d69a682cdba08f8d3062983b4d4910fc0936022094caa9a4c226d8a2c8cd7466d232f80cc406ac06b781ada916c11f1a680866003360226d126409372991accec6b94100108f885ae462da32fc0d040d0a06ad01ae0080c8996031b2f26c168c061e05b934c8d1264089b466ba32f8174d1dc6147c8a1f02cd014a9a3ea869443300d7782002316d0c6c861e298d81605a612d31178a505ae43522352d197c066206b5835ec0c50865245d3335b82d734c250cc00682068503568132c3c9b6bdf05ae434c5194999e847c8200211f1147c8c5b447d82878166c45165994232f80cf006840693835d87950052a68fa94b8d1076087f041f14ba80c6c86b84330034981a940d57a5c50c5b430f019440b028d4a43300356979d54abc2004316da5ba058143100327851b4316d1ffe06510b490400423e2335c0ce2089b423b223ad116c08b3041d824c8809cf3c4a49e52c259b7235bd1ae486ba465f01988199406710330833bde74411f1a50e52a7465f0335c0ce2068406938226d08ec88eb423414ad0a4ec121a08008a3e450f011600a548406465fa19850cc00662066b035c884ec221e0800847c451f2316d0cbc066a067501a040d4006a406b7812190ad80a1e228b2f3a10ce48ce64330019881a140d2a0295309d8132c08875e55820ec107c5208431b219382c0411f1119c08eb4338a3399197c0662069781a800d480cda02b60226d10fc0937057f3482c545c1001147c8c5b4675219d919dc8cef465f01988198e0cca06658335c0ce206840693834e80d5006b406b5819840d3806ba044da11d911d685501afe211a084ec040642952105008b40a1f031b33e4c0c3c0c2a0c51047c42d72316da40237871c0f0226d11d686714339219d1197c06600665033a80d0206a406b7834281adc099619b70f2ac82f6063645b9218780ba8062842c02160515be0937196e8486851f216b918b68a3f050f818d90c3c0b46031431dc50c200ba616e50568798951cf66833cbf5e750b1a02c88ecf823e2316d0b280b2a059581001147c8b1a02c881f210ed0894b0280148041136d20529043be682d7230fc0ba815fa08008468041f3d61853d822d808eca4260ae90400466ba3369197c0662032f0339808ec88eb445b3a728567d1f382c8876885ef03078645490c5147c84a404a50252c0a52052228f521644727c11f10b5c8c5b68e7816440ed004864675233ad19dc8cef465f01980198e0cca066b81a101af40d07035d02279110c35ed5e5b22658187e0ba69b21059179c10400423e228f9114c08a7022a01208120c09070403823fca3708acf28dc946d008a28cda4331033980b2208eb1d1509ff147d0a3e44ff828f9a364894b02c88e8aa8d7a15a075d01146147c85ae462da16441d1484764338a19c919cc8cbe0330019880cd40d2f0352035bc1a140cda06950226d110ec27621b12287c0c6c861e02c021750545c11f1147c8c5b47ff0f4089b42850602860291c14940a4b051f8287814340a1f272d339fd159c0acf02b4145c4a2e68452072703a380e9c0751075583acc1d6e8ebb28b93be0a745516f82c80ebf8743a16426e95459d0b082da75bb22d7e16ece49625c11c3ea823e2316d1ffc50b6289e039fc0eb80eff03db03e1c0fa80fbb07e321e8558ec50b4428208f38a0b68cbf4330a3319197c066003310331c19ae0d1e033b035c81a2e089b4243218d9139c0932024c03258a092062c5a1e030ec13d41ea616bc862e688c22dfc0b8005ea05eb02f5c0c7c0c7e039f03ad80fc0c3ea5af022f2c14ce05310605238ad1c5c8e2f43600361c1b140d7f036b037e80da80e1605ada2d69595605a005a70d25876bc11f111f48c5b43173217ca1c2849002850285c1cce0e9f07758122418e607ba479d22f2c0a08481b2876143d01d96d0f8044da335d197c0cea033d035bc090c8636446727fa823e210f893624ff61e4d0552174585c0d18b48d87030c81c180e147b3608f8865e4330a32f80cc40cd7033b0226d090c843e0220c9b2a86ca395c0e900ef60783a1dc9179605048cc5047c6864a1f6168188f3e681fa14100cbc86615c8fa32f80cc409ca066b819d85f5e1e5a08f8c5c8681fa19790cc28bcb065f0198819ae0676044da121908824ffe1df0239790e5c850404e548d087ff119803f1410011ffc503f073f81d700fa807a1563b0b1e40a0823ce282da32f819ae066e0338819f80d080696069d0357c1136843e2836141b80ed888e74475b4254a0f6bd339c630b5e47ff012600882087e079924209096208b604c7a1f3112ec3fcb030c8178118b485c41e4da1c71a0928b87426401b00147605fe037304e08200211f1090c8ceb433b233b90cc006620663833581ab6069c2609500b8254841597424100108f885ae441d824c8210484864258819d9131e866205d50356c16e4cf7f1e5b217ba13f411f118b68ffe067501a280d1c0d6f0243227380c6c8498064b141240c58b43c061d81ea511ae27aa0e388e3a471da1b000d840d87036b0cba40e14346616b7040142a902f2c9f1c5024439d03ab868188f3e67ac21c210e12870a428201b000d840d8706bf81c300dec0df2071d88f5118b48418030c818602a1411f118b6cfe9280b8226d19ae8cbe0675019e81ade048653fd063683600dfa823e33fcd9ff85003465f019f89ffe84410243219d90cc40d5b9825088742a801008083c08be42b802acd133c866a08f88cea02432110477c0874c42824d8e823e239790a0848d044e501cb967504c12422096a8823e3272891eccf344505123413422887f02208cea27eb4100108f888ca27dca39790a0848d04533827288fee072e59d413f0c91ec847a445793f55107609320b54476e8200216b911368cd7433623369197c066003310343c0ccc0cff21ba82dc90964082b04c7a20fc203416b99f78089b466ba32f81a1e43758e71047c449905aa26094100108f8cf3467d4220ec126404864675233ad0cec8cbe0330019880cfc0cd606ad93048443c100108f885ae444da335d0cd88cbe0330033a81a1e0d360356019981a7606a90243215401196040667c993a385b943ffc0bdc096b0559a5668415c11f114ee0aa727a513d609eee4f3467b7b3dfc11368cd7465f033a878c888cb090d0400423e216b9107609320203212190a7c6a920b5c8e5e4282123411394072e59d40f4cc5b953cd19ebccf21453d014f89ec8089b5b15a32f80cdc0671836d066c466d219800cc40cde067341b68475a19c519cc8cbe033113cbe10b42d7968188f3e438421c290a0806c006c381c301be40e3b054d23169151cbd1a0b5c8b5e42e902d7c9e78b40c479f21c210e14850403600361c0e180e3b5e8f4ee2277993c849d24cf2f465f019c411d649ca247b2b4d5141447f7951f0400423e233a80d02362b4243220a8088209960268234290cc006720475cef8823e2316d9e128cbe0675019e80d020d6f0243218d94ff4840047ff8d8ad0882082a020a029ec132c04d04685219800ce40d4e9dff040047ff8335c0ce2069603530226d9dfc8414053d8239c2c541001080c8a7e443f815c411ce49ca247b2b4d514141a113085040042d7239790a0848d044e501cb912f433cd04c7a266c10540ba6026d210191a1e887f9da1040042d733b391cbc85042468227280e5c897a19e68263d1336082a05d301369080c8d0f441d832f819ae226e0800847c462db3add9d2804864675233ad19de8cbe03300332819ae0cd606bd01ae811368636441d8221d0bec062102be0652a75aa2f2e74a4100108f88c5b4243233a919d686764677a32f80cc0066206650335c0ce20684066b019c01a3c0d16035d0226d139c0636441d8221d080c882a020a0134108ec09af046d2188427a411f11264089b466ba32f81a1e3be043a62141086eb363a1ffc0b27039c039cc0eac077a03d803dec0fa20fa747d5ca3482002114519ae866c466d232f80cc00662032f0333c19d4067a0340834d81a7c06ac06b781af01a140d2e069d81aa419cc0cff1c99937bd9cac858416d3add919b4004764475a11a0116c4dde439c040687ff839d81d5e0f9e86c10400423e216b918b68ffe270193879164e05940595016580e700e7303ab01de80f600f7b03e883e9d1f560faf43cf3361d155e8ad705e58141017b405ee25c082dc95a6a05d203b4338959c5e08e742b88105053f42a1c08008aba455da2fa810760c0a42032e23814f61f22080084764475a1050080c883b02104d828200211f10b5c8c5b431b338410868086a04359384416e48beb1fad855e9e4f85ae8200211f10b5c848645a3811081274c1b345f582fbc16e489961e4dcd838200211f11ffc045204530229c1c9c0e8e03a701d441d560eb3075ba3aec1d7e88e7056b82f2c1d14cb815a6b0c5b47ff936b80c6ccde5472701d381d560eaf66d40ebf87ff9376d0b082da74475b37781ced0d826ec8b77f42c80e87823e216b99ba405500243337140ab085ee26dc8b7287ff03ffc10cc0726039501cc81cd40e72073b239e81cfc874102b4bbe0823e212199b7205ae47ff82dc978c885ee053d021f80b38544a1cceb18e0800847c42d721750174c0baa05d38f2880ca484065b15cda487ff82c9c1ce607b007cf23ebd0b20f47616362c7618624da3824d042296351364d89e415226b943afd0800847c451f23ffc114c08a70757a16481d14894b13a184749c99bccf99fa8b5e82390e791d0bcf2ac9b1018da1d2e89ca1ea83c83851f2251c129723620b42194a08f88c5b42ca0165855942358203411f118b68b2a02cb0abb823e228f918b68636424321251154c0aba464d4517851f217d8146613721ffc0fff25e701f881cfc0e7f075b81d701dfe0f6b03db03e1c1f4e07d407dd81f691f8cb5f802b4828f91ffc4d2b44a38297c0a640a670254812a068cc876c436b236b91b5e86d846d921b000d840d8706c501b180dc80def0703038280e100e26071581c701bf60d8603808386c1b8e06fc072308f380c588c5a5e8d01f3116163847151ab1459087c09fe26240f3c47046436425ee8f32a694a2b3de9941001147c85ae47ff0223858f22c761e8ea4158479c23d4482c81db1129609fe228b210f898b88a5e02989319409cc89ae11dc133b90d088d0a4685a3439197c06600331033280cbc0cea069b01ab019fc0cce034f0154099e20b7242f7012c87a660ab344c7a2ccc083c0b5b420321c210e1486c006c3bd2085af21748994c2e1e08f885ae45af23ff886c84ccd432f219850cc88cbe0331033280ce20d0606af0265816e4899f42e90257c09600b87665401e850f9886181ba9a316912640e3a4473a1b08115f32d2080285ae45af23ff899060b7242e902e1d63924ca803e6332cc7f96219a4fc8012c40f429082430c020e818b48412471d220b80d840dda09e3067e467f232f80cc006810679026586b56099f5e55812c54034c6d12ce2f34608008ffe1fe5886693f204c91425881e850cf08cf2484121860197c0660041d831696c5686720473a1c71116732161ffc219a4fc8012c40f429082430c021f818b4900f438e2d6ac0d8038c50f99040145af23ff80d588d5b465f019880cf00d5f033b03418132c099f4258842091074087e02092403d083005e05ad582a690ba407cc42a302e1d63688c2f186230be837421ba50dd486c006c3836281c7e0e3b070b47ee82003312086c84bee443f9313c080c84b104cfa26bc97f6a19a49c80cea832f21985197c0662033f019d886f9302a0800847c451f216b916bc8c5b47ff03ffc0d088d0a4685a1a19197c066003310331c0cbc066a0356033f80d280cce0355130481e64cc1905b9217100bdc04b21e9982e1d4334b2b045ff02a3812ec041e116e2221d080c8516047d820ad0a5488b60643059c82d722d791ffc05d205c3b0ffc979e1e86080085ae443f8c034080c8b724258825e90cd416b91ffc436425f72110410fe4bf405b92174812f44bfb5ba981f31636890f9718b0400656d210190ccc84b10330033f90cd41ab11abc8cbe06650332c0cc92b6a16bc8ffe079932f750d588d5b465f019881abe0d0604cb0267d096007a142f02174887fe2e1e0b5c8b5e47ff02dc90ba40b8761ff81e850960099f44cb21a05197c067e05d51f908200211f1147c85ae462da3ffc972c4b734433010d010d4086b0242024280e4c072a0399039a81ce40e76473d01d041d0e8ad702c802f2c97022d350727a252c11368cd743362336d197c06600663834f80d580d6f0685034ac795604d1431b217b816e4bbe0451f2316d159e0beb055f21944193409fe0a550400423e23ffc08a408a60453839381d1c074e03a883aac1d5e8eb3075d83afd15ae059005e592ddc77c0cb8042994661969a83a29147c8acf0228a33690cc40ce604ff08e7851f2251c12962d351d150a3e47ff92d781f660fb7073b81d600ef807b103d903dfc1f3c0f9f03ee30d811796094704a581da95b4e056a84e14a8c433f233f919fe8cbe0330019880cbc0cea034081ab00ccc0cf206850336896708e5703a403ba81dd6077a077b01df80f040f076458129b015ae0bcb0228a226d8cc4ac6a02988282879120762656d0771851f32cb90b08363b1bb38b69d6ec8894b0228a2b3a458c2d790c5cca8d258922dfc0bd40bd6031f031f80e7c0eb607b381f440c7007e0652982b5c17960451444db0fa96bc08c0a4533814c41c5c8d87256d4a12851f32c15128e094a04a592c2c15af2c260f580f7b6bc94a50456792989110c227a8ce80451444da2b38159e485f021f12bcd14b40a5f02990299c095204a81e2d1172173c8481b902508fa43173268c948c45c845e592b4195d2850a050bc9b38200a23e995be3be042040243c95b40996074bb0e804cfd2b7495b41cba13943d77452bb7f28200211f10882087f02432101909620458026922a9c415c100108f888fa43172154817964aae428481428142e0e67074f8122418e60ecb574582828904c8c5a4b81a68451b0e0441043f81c180e140486420322d6d16660b3f424a2186408b83cea0800847c42d7218b991ec8a0a23fb92a3c7a7ec8d04d08a110410fe436402432101916e4bca80258817481cde84d25c470f34517b40d87060521c280e4205fc0ee10b5b8200b278047d42b5e330428f992bc86ac46ad2356d0d5c8d5e465f019800cc40cc706650335c0cf0068403530357c0ce00d4a033b01a840cc84a4344a38252812962da72529929b094d48f6f07d5b5e4877501de9af252951159e089e444302b5c94c487ac248f8f8fa5279295d14160e66074f0f3811ee687924505068441796f3526bc887b024978faf82b4ca5187b381f45af2529389496c8f50fb107ac07c7b217e48fd29186bc88a0b073303a79e9fc39cc0eac07b07a7f46740228a226d159c0acf021f128cc94648b27073981d580ef407b007bd81f4492c4ef826ecf19820800847c45af218b994208b7f02e0017a817ac063e063f01cf81d6c063821f52d7810fc0859005e58110410fe0a67029883029090c8406471730a1109620d8704d7886681dae92b1215d4962242f92258938a49a30200223e90c5c855224f5214240a140a17073383a7c09120c7303dd23b2d179604a90505120995d1617034d08acdad18b48d87043f81c180e14040645adb0a11167e89af030cb8eda407a100511f48bcb24e5123d9141447f724ef0f4fd115408ab08f50400451f216b91ffc0fff2468268450882087f21b20cdad080cc2845e54012c4135e056c02c50263d8a9c17820a640a670254923401d16e53e08e449bb452d0297c0a640a6702540f5f073c83d7d901f08fa43173268c931e850a050b81ee9179649b0079322729bcd4100108f88441043f81219080cb5ab022c01251155404d244af825a985841001080288fa431722cbc1664073a07570d0310e1086c006bf837e80acc8aca45fd82a3c0f2c8412443f911d82002100511f48a3e6407a2f2c92f83be042040243c9300436944e503a5d13fd259e1ffc053121b2116902f04100511f4886f24b8214c414ae0a0602820de680e608e5e61bb872e851f23ff891a089ca0397221fc13fc436423b385e0843f8cdad080cc2844258aed282c20b69d6ec8c8b0915f0ad7051f322f5128e094a04a5814885b4e466024a8a3c1d68c48a0a0ec548c424a403e3c0ec007ba03a2117510edc8531782d0bcb24a0a282c1ccc0e9e03d60b4d5e7052445159e491f2497a399c1d3e07b00765ad79114140cea4b81a32f81b0e0cd706f38c50c3422427692568e7303ab0b4d43b44d79119d48cee465f0331c19ae06840683822796bda888604cb3d218200a2d7914e6053a075303d6c1ef607be07672f1796bc89a1146752c5053c7524391d4c0f5b616f48f52481a1ec06bc88cea4675a32f80cc00cd7034201a22476d23d9141448fe473981d598c34d79119d48ceb465f0198019ae0684034448dd8745c8d3847d218b918fe073a0757012300ed28a0a243908fa42d7218b991ba850902850399c1d3e09170765a2828308cc36404e506845918c82b6080288fa646aa22a811560e8b450511fdc23d52349141407287a7f48cc1e9fa100511f4880f0244436982d7227287a7e872e61b209e3916e488965c350b5e45bf81cf81d6c35e0476ba14c495f519d08fa40451444da2b3c087c489f42c20dd9c5b4eb76464580d5be457c1640783c28f90b200faf07c781d800fb007ba03a21228c6e9889ca24500f3685338d19986e8f50213fcde1e8cc048962443a2c9c1ce6075603d803dec0fa2ef821cae0748077583bd80efc0f0745e5919890a620a0602820f10c1dcc877261bb8771851f22d790c5cc86b45bf817a817ac073e075b10fa96bc087e045e58299c0a620c0a495f038b91dae89fe06c391cec1c7607a0462d218641f2e8b0b6f0f485f243401f622e4423e990c6849005e591c1e42e5218517971c1e90348bcb8e6f0ea607ad8e7e87c7c23e90c5c8552240d214240a140a17073383a7c09120c7303dd22f2c9036482644e503c9910fe0441241983b2d2e06ae8b06c3831691bee06fe038301c281c5c05511c4d82d6d16b48b3f5c62a30bc0aec06c01cb9037bca0b41001147c85ae44ff0c0348e760b7244bd0866912be04b118582dd4c2034154814d6b91f06f321bd116b686c206c50382c1c5e38d6167f0a677a8b480e452d0297c14ce04a902541203d73b20bcb074581ca1ca7c1d8227bd202c0ec007447a7f0401447d228f9179647db4455022ac08ac0408048790da514bc09ca074ba21fc088247f7023d03a2d13fd1fb21b4c86d446d5a1b001b0e06c6071f81c281c7c0b5b61b88b5a8200216b98e76300d03a622dc912f4219a44af812c409dc840646ed2dd4c0d840754471d3cf28200a23e97a7e880f024410da50a580a5e04e547bd866ba19b119b48cdb465f019800cc40cc7032f0333c19be0cea03408343c1a6c0d3e035001a901ade0cf20685467b8200a23e9147c8b5e462da18b97a7e886e021c020580e5cc6b8044da21fc0882476e45278148013fc04fc04fd81ca10e608e5e5a1e21c711c748e3b438f21b000d840d8706c5036fc0ddc0dfa0386038fc1bb40e270385038b820580df31c4d82d6d16b4b3ae4fe5a2a69153c89860599816800ca8061805f5017400c8084f14320822bc11dc04fa461d91dc5197c0678024a05c8d19d68cef4330033281af406ba78890c5b46b781af1e22416b98ece0b7242f7012c87a66427e131f040042d7225e83f20098f472f212c4174c0ba7020321979197e86614663232f80cc00662066381a101a740688068f034dc1ae40d17213b01540139c04f4026d21cc1099c343c471da1c791b0e0d8a0385040b01be60b5b454d22ccc14ee2ace0b5c9f9045d50c0345b94100511f48b5e431722cbc16640c7f039d03ab80f7c048c063b81f616818bc5a635c01c210e148a67029602728113686c006c384870087c0d7f0368036fc1bac06ee06fd01c300e340df2071d88f511594b89b0ed402e1d0c588c5a4425031390c300986046fba6882d7227dc0a620532052b91be50fb0b9534503014100b8807a6479f316685b94100516bcc6f24539814e81d4c0f5b78ab46ec07d781d800f740744235c46988503014108d8e08fa431731b748d9a8a17079d21e913f20897604bb83c9917f6b2060b5c874c474da12c03f208baa04bb82dc979168e9742f70f4cc159e32b045fd82ccc805d1a711cbc87304fc8225dc6fe41cba08f885ae462da16500f3c8f4b425807e411754097705b9217b87a663c784567b2b0866ba19b119b48cdb465f019800cc40cc7032f0333c19be0cea03408343c1a6c0d3e035001a901ade0cf20685034b81a760d7706730353c1a560d7e8c6b46964685219800cd841707a7f045a080d05ae61b202dc98b548acf1e252f28819ae866c466d2336d68560cbe033001988198e065e06678337c0d020d0f069b034f80d4006a406b7833c81a5c0d3b06bb833981a9e0d2b06bf4672823e2242de1dc16b98a5a4660231aa395c0e900eeb077b01df81e0e8bcb2331214100ee4c3641f711f908b492299dca7c100511f48b5e4317215480b820c170306018f018f40c7b074303af816ec0c6f03f222f2c0c54871c471d238ed0e3c86c003610361c1b1406d6037b0389c0e140e2e06f98d1980be80b5b45ad23029169c05610248a2a69153c8b3b2ddb040042d722d798c368b7f039f03ad80fa243ea5af021f81135c0a67029882f2c257c0ed761b202dc912f4219a42588ba0d080c8acf043fc516a30ba3a981eb639f91f1f0a3e462da3ff81ffe45e14593839cc0eac07b00318031981f5e8cb205e59180513ee0a060282014a91e96879e45172c8482d730d9016e485d222fba299c13940f2b5741a2b3de9fc28f916bc862e5bff1177d78020d8703b42386c1c7609fe05c3a31690a54b94a061582e680a2c0b5b45ad25a6c7cea19028b9e8acf8bbb08fa43853bfc851f216b986c80b726293214808a50099604c5899f83b001ee80e88076e4254923482d72154086c80b7242e9115288b8e076089f108fa431722f2c8b3245a422d7a14240a140a16050b8399c0912091706398af6189ec843e1bcd03c9912f41f90079d214107a8b15ea8b5408fa5df02e47c0910e4ca0a640a0602820f4fd0e60c59a1cbd0401447d2246c0810090f21b4a28180a080e9b43a6212f8fc84100108f888fa43172299c14bc053104e5115e91234091b1e8ea3a5d89ec897a043f811043f200406424321d3109623ca817a7013496142875445ed02ce8711c29c318150400423e223e90c5cc562450b0399c1e4cc52f04bd10df93f20087f022083ce9080c848642588f2a043340f5e4765a23180c3267b60800847c451f216b91ffe3be04397314bc12f4437e443f81104080c848642588f2a0131ea19a02b60162809f805d405d3823682c042d790fb0b40c45e581c210e148e1643600361c1b14070c071d838bc170ec53442988272818b48796430c025e83f203cfa78b48608428202f6827d23cfa147c8a4688c5058402c80b69d6ec88faf870f088604bd43518200228f90b5c8c5b569a0f2887eb60ba604cb0101979560440031b22afd7ee606510a55089b466ba19b119b48cdb465f019800cc40cc7032f0333c19d406810687834d80d4006a40356035bc19e40d0a0697034ec1aee0ce6067f834ac0aa00bb689ed09fe79d107ba03a23be08200211f1147c85ae462da3ff88894851602900291888c409961e5581345133e863645ed017b81554095f028d0146016e4848642e901248850804944203222bc107444d3225f23eed19770faa11f4862e47ff031e818f60e86075f01f890f348cbb04e50f22588d20e2b4717a1b001b1406d6070b0124568cc42b2870444530200a2d791ffc44692251039fc0eb80eff03db01f501e6487a96203ab1d8170e8a6702988415809602f3a020921e851f8c8541030c0d049a1e4bce8080288fa624aa207c1236048e020403a5d0ec08e9b44e50281a1b4d123d1cae0eeb077b01dc51394f10e8918872e44e537f2a244227281e4c079677c1040145af21548111c06084715a1c591c5e86c00361036281afe070c06c7036581c3e0e16020922e1d10f6340c02a0810710ba290590258111ac0edc86180ec93be05ad5b0b082c2016440b200b1a179d01db96cbe1f3a0800847c451f2316d14640a330243218d9166e0bde06452fd6109a48ab34413bee1875303d6c616e858402c882c681d9c8f775bbf88eb87ff110f51d4c0f5b03e103e1d0f8c0cbb185ba16440b200ece61b10f8f851f216b918b6c37e04cb0f2ac09a2899f431b22f680bdc0aaa04af82dc90ba4442b465710e11e8141001147c8c5b47ff10fd00fc40e7f03ae03bfc0f6c07d407dd83cc988102c79163b1101d14ce04b1082b0101947a8897e082c81db113fc280642952fd6c0928b5ab064b83268084488e62a150ffe87030b5e47ff0b1d8170e84b003d0b0ffc5e743f1a0a08061817a7031690e388e3b43600361c0dac070a1a333d04a1f510f991cae0748077583bd80f04077161b682729cf6c2d7916fc079844e535e085af218b987888c170306031e818f60e86075f02dd818de079a48478272879128e2b471721b001b0e0d7f036801b581c76346621e5a1644878add9e0c5419ac12722402d0fc89cdc21b10edb8200a23e9871a43b24437021bc102c072e44e502fec7912b7f24beb813791c568a370360036fc4c3c28f9870a08fa431730ea1165c079644e502fec7af8402e080288fa61ce2246c0810090f074ba1d81139443694282012c03a64ef8111f4862e42850285c09120c7307932272817f638555640a2b6c12ec1f906161058402c881640870c076e5bb22db49b2fc28f966dc09ff0a550ecb77c12f3a7a0535f842c890d883b6416b986c90dda1ffc0a06028201ea50f4289773f210b72570d05ae96d3add916da4de1e0c5c862c462d2329de3cc16440b20076261b10f0785af2e47c7240b93245b9b90182f7012c8269428f90a00f6161ffc0fff07d981f691f6e0e7703ac01df00f640f7f07cf90cd513ee0bb686a141780c5d0bee09b90a3e47ff827ec13fc04fc04ff83cfd0ed48f4e5e8101f7111f4ada71a1e21c711c7c86c00363035fc0dac0dab082c8f63011ec88f7423701180248c1001147c8fff2141a1ab11ab48d5b46af2f2fd197c0660033103328159c0acf02b40335c0cf0067e03420349c1abe0cd6067d8359c1af406760683035c80cc842c2078ba272c85b889ae19d4212480874089b421f021fc208e882621700cdf48606052a424a226c8104e263e08028a3e462da18b90aa4088e0286014400c6c8c9605db105d1196c0640471fa1c810e428722436001b081b0e0d8a036501b901bf60d8606e381bf008780412426601544151e09aa43010acb87ff832b866dc426982ed0fff079722fec16bc862e42a902ed882e88cb3065b019011c7e87204390a1c890d8006c206c3836281c560dfb07078386c0df8060642a8c25b8200211f111f48a3e462da3ffc13340876044db0a3c1e5c899604e502fec7956063645db105ec853c098f42588101910fc048642490287809a28bda0303238ad0d8006d6037101b9809228a3a83890400423e228f90b5c8ffe020f02ea80980888745f981781145e0c3e049b8cdb8329411f1147c8fff0220909d8090c8a1e02952cdb80fb88bcb84e7426f0801426361342266810ec0bb684e9047c422082218135e2fe520bda12192d4c1a12147cc26c18b72d34456702b3c0ad0c0da5d16bb4609a2899f45553d5d851981360795618da17961f721ffe0f1744e582ed884b905d21ffe0f2e44e5106d5159c0bfb212a2bce9e7cc17c4170eb89b45470222c0ac88af70b5336be1d1d85f5c838041ef0200a16b916bc8fff02a902ed882ec8c0f44cd021d81c568e2e44cb81b001b0e2f3a06df81be81bf40e0e038601c681c7e0e3b03ee21544810004124413108b112ec0baa204482dc90b882e1e843e3c8742e910854208e865e465f0335c8388889b451b810f8130e137a16bc85c4025902e1d131eb89b467fa10f80cc40cda113705ae45af218b90ba405d405c3b081d146e0a3b0320230ac18b48c5642c60c4e823e223e91ffe41c444dda26f919ae8cda44c3a10f811160cbe033101245199e0cea067f8124808449f9002432232c1e7eada7687904004200a11f111f485ae47ff8295c176c417644cd021d883888997066ba19b1137689be465f0198012ec043e0445822280cbc0ccf067501a041a1404914209226580924082620bd81219080cbc8742ea010891196046a03b5214087a74266810ec099712d5089b8371237191b8e86c006c3836281c560e1b039129c78bf5089b845f08e7979d0f40a0d8c194915f62afe080085ae462da3ffc176c4176443b0114519ae866c466d232f80cc00662032f01a041ade0d0a067f8265879560636464b105ec790e85d205d50f2883f20098f420323cfd12be083a0200a2d790c5c8bfb02b50daf8181e84124715a1c590d8006c20386038fc1c3e0b874320217c00a820c360ba305ae45c502e38268432cc196c19021ffe0f176061a27dc14ae052e82df0acf78950400451f23ffc0ad440f70797304f90d588d5a46ada357967508cbe0330019881994094a021d0335c0cf0067e069381a201a0c0d7203320226d0994087f1b5f01019828c897704d903d39140c050103ee23cfd66dc0a1b0a550400451f2263d82668827051f8291866fa1252147c8fff209b0bce8824887dc44a5828283b543ffc12ee40cc1e9d04004200a1548136684da421f021fc17d404064607a20981c568412436002a3daf4428f90b5c8fff179d01f7114140504050301da91e7e8f4e451710424131e8cfe59e6a1980087408b2050d833c81a340d6a1fac027696b560b8b184f040042d722e3812cc0b7245d302e9c81f20406465fa19850cc006620344034180994136a119e087f262d040147ff815487922b7da06c3836180dc20df2070d8f6091c568716436001b080dcc06fa06fd038381b9405512069a356d0cc406761af202fec8100041260658d98d140c050203ee21da9161cf3c608028fff05fd902000824c0cb1b31a2819a2f4100511f48b5e44458124510ee4098204f0b878200a23e916bc8fff02a90fb8c1e5cc07e45670f2456fb40d8705fd8ab706d7c3a37070d8303d1c568716436001b080df40dfa0707038fc1b940551204001049812240960248a21dc81300b875c4da2a38811289ba04d329458106e153a0be2096f09ad08fa451d0222c14d6893b0acd08fa4317214501454049143202222c0b50159a0c5cb89b454705c25111624e442b22329c160c16a6151e088a15970a3e47ff8f2fc68103ef220392251c1296076a6039815a9e5bcbce96d3c11f111f485ae45af21548800e88720439810e80ad43c915bed0e8dc1b0e0d8603708375c1bbe0e1b1ec1238ad0e2c86c0036101b980df40dfa071f839281b940551201ba1710170e8bf7201c0d17408a08cd7465f0197819d41047424321260092285141fdd23ffc12f60f4e451b829ad7b180a8e03b5293910b08f5a6087ce26e0b5c8b5e45b921748170e85f105fd82ea808028fff200d210f86c568acb465f02a3c19ee067e02092263d12de2f3a025b213590fb884ea052b013a068b0d98e68ba045044c7a335d0cd8895f065f0198009ac8cea06b7833c80cf8050c052f829580a280a2a1f3a04b68200211f10b5c8c5b47ff03ffc08a28cd743362336919b68cbe033001988198e065e0667833a80cf40cfa0349034d81a7c0d6f0333033c80cf80d1a0697034ec0d640ce6067f834ac7e6abfbf422101100090c84065fe302dc90ba43fcb04c7abce812be09660413820a80fb88f3f5fac018d917be0c9602ad22cd8124e3fca0f950baa0b5d062e458f0bd385ebc190208f885ae5e99812d010568b8a0493055a82d72fdc116be3d331fdc82e384c7c100108f88a3e462dafea118bc0bdb02ad22cdc0c880c860243214a909380a2f0b56a10842604100108f88a3e462da18d97f38048645a3814681274883f046b84c08200211f10b5c8fff1fc10bce817160b8a03ee21569166c0926049381f29105609da058f0411d1e7e883f04bd818645c06344b462d2fb943b54100108f88a3e42d72316d0b9204b402ad2411d124e04211fb9814a90ca00651157f0c5b43260326855fc11f1147c85ae462da3ff816e4bf5a031b22f7c17d63f5b055fa2d1c0ca20c9a0243214a9124e055a45d50fcf84c7c17502d74316d18bcfd56147c8b37028804948200211f1147c85ae462da2ea8174c05d404c7a2afd7e7c05a2024322cdc0a20049442ad2209c0c84104742952f5b508d828da0800847c44150411d096c8a7e5eb6accc40934121a080285ae45af2316d0c5c8fff02a802fec0ad436be179d0f245181e87dc46c3838ad1c3607100360038fc7e140b7242e902ea8170e898f42f88257c2e921047425b220e80824854102e8a30bc185607ca43202ccc4192c362b1f84063682d72f4cdaf3411f1147c85ae462daf0f97a660b7245d501750131e97490823a12d914fc842242870166866621512424321908126614aa147c8fff04fd827f809f809ff079fa1da91e9c87dc56d38d0f16896871c4881bd8c84d73edf85d50b7282d7217296644100511f48b5e4317215487ca88a56028a0144814543ea645670f9e8181eaadc1b5f038ad0e2c86c0036101b581b7e06e206eb01bb80df40dfa038601c681c7e0e4a06e50387c092284cc0274015440c8085a802b3219590ac8a9f00222012780a8c0b874209217c412de0541026a21745082c23d444c3018a506fc100511f48b5e431723ffc0aa43cbf02b50ab706d7c3e7a0607a38ad0e2c86c0036101b580dc406fa06fd01c301c7e0e4a06e50387c092284cc02a8819010b500566432b2a7c008880b874209217c412de0541026a21745082c23d44314b45e8317217f0558c864042f88f61871fc11f111f48c5b431723ffc0aa40c0f4715a38b90d800d87036b036dc0df40dfa071f812450aa20640424c016a0192c048642b3218d9166e33311cfc012780f94876a458f90ae9f0a87dd4797e3e407c9d05585e1f266f82b50ab706d7cf7ea2d4acf5a19ae866c465f019801a6c0d3b02a80156110e6043a67e705fc05fb0b1c47b5885ae43172171016e4be285ec721b000dac06e2071f813300c80be2b04d3a37290d8407167b1b095f04bd0f7004c7c23e91ffe3d8e436001b880e180e3f02660bce80fb8856a1bc7ae4e01c5eb9685ca123628125406f414d708fa45af218b9159c2adc1b5f0f7e90bf83d8942f8818211c568716436001b080dc40e3f06cb037281c8e04cc03202269d731689aa45cf812583254100516bc862e42a90303d1c5687164717a1b000d840d8a037101be81bf40e0e038601c441c7e0dca037b01bd0099805511eeba17c80be2064045c3aa7c1194e0a8e1c4da17690b5004263e8d0401447d22d790c5c85521cc92269d1354890e020c824a808248a6b4547893910ac88acb4655816a5108c0b1602a7217402a1423e9147c8fff04ff827f813f604fc03ee21da91e7e8f4e4615825b80a3809a74248a372d08c00d8706ed84f182b53d89823e228f90b5c8c5b44430f12919ae866c465f0198019d406810687835bc1a7604ca164d026dd136c8a320519825e809780486431b22dc978c80b3705c5055a8715815a8304423e9094c094f09230b5e45fb0ef8d563454803044cdb82954f245557e0b5e4607a18210be20bf7170f39d90f750fff07cfa1f61095239e40ed3059079070fff1e218fb2823e219b16cbeb5854330010e8124ee64e0b5c8ccf03560d17c2114100119ae8cda465f019880cbc0ce61a3004068475a950057f42339a9a41998415c209c24a410e808ec8926155f0cd7466d232f80cc4065e0675033980b0cf3a272202e1e15ac0a5a052f812a0095239d91ea281da40e500e8b1caa0ec782548e764765c2b59af04f22578b618aa74763cda58d416ec14a63bd9856b0b1a82dd8294c1a043bd9963e07e982d7212f8174e13da0b8c16ba1ffc0fff03f0839f81cfe0eb707b581ed81f0c0fa703ea03ee80fb48a3e44e38f2fc6bf0f47a0962267e1c7e0e3b7a2f3408055b015a455f01fa60c5c86161caf3cd185af218b91ffc0c5a43162f4300c808c4705c3af3440c30f4261ffc0616061701f310f428a7b022f02598415c23e979fc18ba1ffc0fff16e48f3e43ed42d6d16b4bc03451d028ec824c3ffc1976065c0fb908eb4211219c5197c333e0c32316a0d588d5b46af232f80cc40cca0338819d80cc808eb423b2100108f888ce02340121908b0101a08f88a3e448583b291296f0ee085c1d9a75d0f33e08028846042588f68e3521109a2ec2b5c2e068d8778a70b5e470db888851f222790a50113a0cbc8661465f0198819ae06761af2089f850f099f99f2a3579680e8cca03323cbc9a03a21cc0874d08a08008857042d8406843b03c3db2dcf25cb81c16b919d486764677232f80cc40cc703420356c1a0e3c9c16e50a3e450f82f78268c28f9143cddb208f8bc9d0557a2cd8243416b909620baa131f05ee0b8e04d08221107b84cb017b812d6134215aef0460b223a2e1b0ef246080088731b2da1019119ce8660c5c8e2e03908303d0c108bfa679f0a3e5e3885ae85fd82b58607c16b91ffe0fb207db0b72831722fec15ac391f05ada303d1c5ca0de46c3819196a3c1918320428f9138c087602f70114519aebc690cd909c6043b0d01c08a28b72466ba19b10bdc0cbe033001a041a1409967837040042d7219780d580406429f0b72839b3a0a87ff8e8303ee45d4071dc3ffc0f7c0f9f43ec22b5dc3c41cd874143e3e0e14f146787e101a16b48b5b483a228e9e01c5fac24342f6c166e156a743c84514439b42b85fd82b582b2419803334194831b42b5817f62c6a181f059c155d0660197f0c5b42ac2321c557c11f118b68ffe07ff8282c0a0c0a0e0507814201ccc0e9e077383ba81eae07ac07af81ec51ecc0f6707b5a3db81ede047e0240018c418ce0cbb1dfb83b2909520ad778350bda0ab1087609a33c18429896d382c88f0510a040a07238308fa5e088eff8b81c23e90c5c970348b8841a1244e8d8705ada2d69127e0daf039085ac11956412622568b4f2d6108fa4b81a2f2c22e20d8705ada2d6920e884a205a7912b851f211c8771c0ad604ff0ef610ad03be042c20d8ed163407ae5dcd8cca808008476445b0ce2c2034124510ee104a0be40b874b810608963b0b1e458d43bd945338d1993b9ea71e20accf52147cbb771dd583dcd73c83bc61bb78b1a87220106345e38d038181e878645fd8271810ec2e830f250584163b0b1e458d410561c880cf5120c68b0f05e381eb962788c0f42fe30c48338a3399197c0662080323368b5d410010d588d5e465f0332819ae06642d770a3e44e38ee640f248bfb1dd20b1a8c9dc1610163407ae5dcd8ee6910e60a7b0228a1771d17c11a19e845d0c200410015e7486ac46af232f819940cd703320114108a2887f2d790acf1dbda28f9138eee220e10ba351c2d36d20587028f91ffc0fff1afa232f874468cdb4663834ac1afc0cb20a553a6703d72db4876e284e104e50272c0f248786443b2d348200228f9768a0f735bb10e79076a2840204398ed810a08079c44e38259808b4045149ab89d7856b82f2c74de0476422d0eab80f388786430c8144876980c5a45ad22d6d1674e7ae768e8a3e5d2ca32f8138ed7d21c2cb94a0892a36281c5ee576147cba6e11d73a6f0475a11d9761ebb3f1d3bbb3c851f221cc138e90c6080085ae47ff8ec4574e284401d5704019080c8cbe065fa33190cc8868c034b034e80d5006b103300331c1994059c06a501a841abc056c1d8b0ec68155c8ab702ae0ea10b52469e016742d6e0b5c8a7e45cb81728276416b91ffc0bdf45c78172427641e7174b0eac6147cbaa2427502c6875fc08be5d58a337908800660033602b5c08a0bae742710d19974761e4a147c8873056b8eb9d68cc86d646d7ae8ec0d800d8703c9238ac1c3604e20443041a008a28c0f466ba2fa8197c0d0f136f356d19af3acc051f2eb70117c8cde4330019b008a084e204e30eb203c9410010b5c8ffe07ff8100810e604141d57011390cd88660069d81aa40d64059c1337855a8443011000f24baae03c321449d6143ffc1a7606a902ce0aaf83172e8dc14d68a3a051d8775416b68708470b21b001b14070c071f838bc20d0064042f90608845f24019197c19ba08008a3e44e3021d808a28cd74336232f80cc0100646850209c4cfc10010b5c8fff03ce2116874b28cbe034601a581a7406a803588167074ee3a71422001019197e8cc6433221980198e0cca06a501a841abc056c1d4202dc9150eea0a0c22096709d905ae47ff02d7c14fc0c3f02bf21570155e8aae443b0bdf8d3c112582002cf951abc8cca0332011a0203428f9138e5daa147c86714673232f80cc40cda04e3ba23827409ef851f2271c15ae3a56466ba3369197c06620673028f913fc08eb423b222d808d0401a0a0208cf1e8f04514228221cc10ec08860220040190f0c970003c9232f80ce23a371d1d8d1986da435f4451f21400665808eb43ce211a40a240f47451b81404535c36bd6fb48d87070d9068837921bd10d800d8a0386038fc1c5e10686fa305ae466ba19b1197c06600356040190ccc0b724439822d8171c20ae08a28450443981100803423382434de8023e4114508a0843a02211006832f286ec475c100516bc85360539814e81cd40ea607bd81ef874148584056b376f9af5b93983172d13417960a9a46f7a37c90d800d87071f81c281c5c107445ad22d6d0c108b4f2f770ace05e5b0b7821d022c809288cf24330019b00ce4044e4473a10f81194251a15ac2c6a0c11062e438e238ed0d800d87071f8379c89cc296814be053202540e7650e6c0ea607ad81ef80b20344d6ffd047c462dae6a5164e059402cb039cc0eac0ef203d801ef00fa00faa1a33236bd1b0e0e1b02c80e70c0f14b9bc456737fe9cdfa1784729e85aa730b0b5e45c3a2f1dcd4428f90b5c8b5e44e3021d808a28cd74336232f80cc006ac069d82ac917b405ee05b921748170e8bc773430ad7721d0b5e5a33236bd1b0e0e1b05c3a17c5cd04d1990c5c86d646d921b000d8c0e2b038e0391818168c5a431623298185619021a76156a1b2c0dca73170b0f029e0549853b814f015e41f26080285520447026a9134e841908790b5e436b236b91b6486c0036101b181c56071c0725839180c58b97705d78c0b8317230180be406404623865685af218b90aa40b87438621b001c4c071c02fa2322c62d42d791c568716436001b080e180dca05c3a26990b9c26aa188e190216bc862e4607a18210bf40baf02f9018b1712019026fe0d19a0c5c85520639051e9a064d1990dac86c0071581c71bfc42d790e148e1646c3836281c760e2f7225393802a902238681c85f1038b21b081b2c0dca021e09aa9a03b4089a07217c412de07164b8209a79afb0cd785af218b90aa439204715a1c591c5cb88e036001b081b0e070c071f8382c1c760b87462d230ad54ace28431742d790e10870a470b21b001b0e0d8a0386038ec1c5e391005c3a2f1c18b48b9a0c1105e105fb0c0f9c84221980e4c0732073901641bff4164070f038ec47270399871c68b0b70f90b5e4317215481c568716471721b000d840d87071f81bd81be40e3b062d218b1188e0bb2032022a690c2c150a3f203cea71c68adb05858e3946ffc8a0b03a73866822903a79c3e4e2b0179608fa43172e2d1142e0e9f063983d7971acb88e45fb02a3927241548181e860845fb0e3150d8006ca06dd81b901bde0e26038e03169185e061902fa2946cdddc100516bc8d7f038001c30170e8a7f0617831691c74871e4361036281c0e0df3054fac68854d41005111c37fe42040205c0ea8aadc155cb8a28200a23e9111c091e0407820581cdeaadc155c82f2c0864e2160c10b8995306a322c0e18b88f18b50bf605470acb85af218b9181e860842fe0ab1917340640462d238fd0d801c7216bc8e2b471721b001b0e070c071d82e1d185e316a16bc8a9f454f229fc151c2ada05c3aab1829281c3215b6e19a0aa40e0a0384384885af2d031179607084385238590d800d8706c501c301c760e2f062d218b1181e860845cd02ebc5c3c23e9147c862e5c1fa285c1cce0e9f03ba03d680f680c7305e58e11c70aa0f264271027f9c11c154817f60c0f4beb826f90e2c8e2f5272215880d840d8a070583858167e2d5a147c8acf1bbba14900a4c37e84467011a1bb0428f96fe6383345678e0d86ffc8e8f03a90dde074bc28f90e5c84e26fd50a3e5c0e239581cd60e7b039722f2c09c4382344fd013f80e608e5e5a1e21c71556e38ee703c36931b130d89c6b0acf5a0800b6b508f90401423e228f96ffc8e8f03a901d6808100817074ba2f2c55722adc0271027f8557cb6934467011a06cb636a90243233a90cec8cbe0331019c40cc20476445b10859a3321b590d800e2b038e02f2c0c5c8c0f462d218b1194cc4b26fe0df3e0802b79c11f50b5e46d7adf691b0e0bc702f0a161872b039adbbbc11f1147c852102920149811d686714339232f80cc00cea033d033c86eccd8520dac8daf46d921b001b0e06c607158386c1c8c0c0f5bba06088200a23e96f96379c68cd040145af222380810081705e582fec55722adc0607a10c81c568716471722a7d0d8006c206c381c300dec0e3b145ba2e7862d41b591b5e8db243600361c0d8c0e2b070d83919bc7c11f1147c89c704ff023ad0ce28ce6465f0198819d40cda0228a114108740442090d086e043782fec2fae26fa0dac8daf46d921b001b0e06c607158386c1c8ca71e16bc862e5a0702e1d17960c0f4304217e99e7c21d86efe08eb46732198819b404514567b6938200211f1147c88ce02340dd81143cdac609c436261a158d89db0442d790c5c8bfa05fb89824320428f9138edd32090c8b36045d049485a70222c2b3416407c7c16403f2411080b4424ea0b200b1a0f9d0f73458d87ae8200211f16ea604064216022d808ec86714339232f80cc00cea06793614823e219790cc28cbe0331019e00cecd852147cada744a58d7e16c76059003ec01ee80ec0074403f203afc1e0c0fbf07c783f1c163407ce42170100108f885ae5b1d22b3c6d7c36d11b690da4c11d68f364338a19c919cc8ce745fd832f80cc00662066385f5c0cbc0ccf0675019e80d14068e03560199819e4067c06a3033680d0036f24439810e810ec0554055581124080c8486478fadbe01eac8a371b7d02dc96df80f4642890140414d686f2437a21b001b14070c071f838bd4e3c22dc184c2bae1514097e08450a3e4517825ec127484f6457d04228200a11f11136843e1b6d812196c5689360413029ec116c04124415adb741eac85ae44b3012d0139c0b72462309ea851b813044dfc10010b5c8b361b54acb7466620402020f0b3784c7c27f851f411f1147c88ce02340d96c6d92048644ff36a98200228f919d48676465f019880ce206610203222d813fc11da1afe8d8646c5a1b001b0e06c6071581c841c3ca71e119c04681b2d8daa4090c8cea433b232f80cc4067103308d5d823b41001147c85ae47ff02cd81166364f596e811d9197c0672432f034d80cc004065af10199819e40d3b06a301ac814f6d9be0800847c451f216b91ffc08eb4338a19c919cc8cbe0330019880cbc0cea033d01a041a1e0d3606b30199819e40d3b06a301ac819b435e21b348226d10fe044102032121914f608b6059b0cb746b56882b4559a2bad0a200b9617bf047c421d021d8089204864265365785af22b2d137e8bb3336d066c5ac2a198019e4d6ae0800847c4439810e8809c28f90b5c8ffe0519026dd127489b345a3363c851f219c40cf004764523b5ab823e228f90b5c8ffe044781104090c8b361ad5a2ac9155e8a1e0288017205efc2eac2fc416407b9c28f90b200f06058d01f396c4c36271b148114167ac35ed1afe0d8ad197c06716bdd040052a7047c851f227f9ac2cd84c200411f1147c8873045b0114519ae866c466d232f80cc006620675033c819cc0474423b22338148e35ab090d043a04598114519ae8cda465f019880cbc0ce60203211a023a411f1147c84865af6823380b440450466bad615197c0520033d093a8200211f1119c083b2fdd0ffe02c80fc6865f01ab1a0443ff81ffe0d27035f032c8b8dc17505b9427f8475c1001686cd08e10e6043a1a113408837d037e9af2c2e282ac41544565c11f167fc28fa0b5cb2a218b70b5e431722dfc0b8005e602f502f5817ae05ec031f031f81cf4073e075983ad81df40f6703e001f441f7c05ba02de018e018ec111c4892838ad0e2c8e2e4717a1b000d840d8706c5035fc0da006d606df81b980de20dfa06cb01b781b9406f0070581b500de834661a99216106aae35336b51043a059b022cc24a428f92c6c3575452b0d4f46af00591076ba252c16340f975acd8d659ab7c23e90aa4090e025102cfc2d6423e9092284921ac28226d087c0acb42b322a3c150c05a012d381ea1146e07984220821fd05b4100108f88cd7466d232f80cc4065e067503398090c88eb423b2232dabb4d53d6ae028fa116c101a147c8a6b5ab7216441dae850002c807e09ab5b54f865f01ab19f2c23e9147c894b058d03e5d6ab804914249028980a2807a0478d222dc10ec34fd08ed08fa42a902438167e0b4e0b590a3e44fb8295c0a5c35331a9e8271c6a9c05911daf0a3e44a58d50c0f508501050301e810fc0b32a199602c687cbc23e96a74049142490d3f408d223ae10e4087604d50f1a847d21548121c0b4e02d622c6859fc581c475c1645a5242d6d16b485a01a5701ea169e289f7052b814b86a4ab4a445050ce303f0423e9147cb512076ba2828140e07e043d02271c169c049142490125813543501078d21e6110ec0a1a62a30a3e44a582d3811f48a3e4248a1248092c0b3b04d503e5d1e3489c6043b0d3f408d20b0b11d7040144dda26f9084c261e08f886714673232f80cc40cea066d012191136843e0220826f83cc410010802847c447d228f9696434c8076ba252c13f40b4e0248a5ae109240496049702cec0a3c89aa07cba3c69138c0876023482c2c11d686714673232f80cc4065e067503368090c889b421f021f809bc8acb42032213d9e7423e90aa434ba448701288127e0b3f4535a11e9118c04620515ab22009741352080288fa4248a24ac11ee847a442382d28238c23e90852042e0a848ed7851f2d1dc0f3084e21a4281f81140c34a342148d208085c3b5e11f48b4e0248a5ae10924049604970145813540f1a443b0d25830ce3b5e147c894b1a468226d087c087f0220882d9151e2b2e08f88cd7465f033a80cf4048642208233849d4d1f81dae850230cf08fa447b223dd08dc4052085c08fa45a7012450924cdda159e088608a108fa451b826f968ca84a104fb81404140c05020248a1e810fc08ed7459d810b81f2eb32a6659344e11f508fa4b5c212845ad41d8909525a4a119623ae0a882dca5e741f72147c8cff4e3521988094896a611f4862e428a028a809228640431202fe80cac893f4b51094e681f0fff056b8f7f87ff83e7c1e5c8f1743ee23d391e7e8bcb1851828dc0a24343c4535a38ed1b0e379e0c5c862c462d2189018942f4e5d19047c451f219790cc28cbe03310335c0cec04864252011082284100119d48676465f0198819ae06610228211002034100108f88a3e43562356d1abc8cbe03310332819ae0676033201219080c84a4043f045082e8a38e90d84387e095012460be20bc70c1108fa431722cb8165e2d5a2a3e16ba08f88a3e43562356d197c0662066b819d808a284a404a50486887ca3db8607a18210bf80bf605ed0af658cec1784178e2e1e0800847c451f2197819d4067a03408343c1acc04064243221fc09480a3267c505ae45db82eec5b94100118b68ffe043b099b9099409b344dba25fc107e05f8464f893a822825ae9211ccefd0a6210681306a1ba999508eb82f9064084130412823e219f919fe8cbe0331033a80d020d0f066d012190882089b44d9a21d82654cc9d16bc862e48340ce9961a2b13c59d68272c0c8c0b5a42d3019011c7e86c007130ce58591679da0c5cb0d1589e2272c0c8cce521ab6a0ae66e50b5e4317241a06302b0d143230272c67280b5a58da016980c808e3f436001c60186e8b9a05cf2213831721c210e1286c00361038fc1c4e2ec20c812c904332233281abcbcea11f48708438521b001b0e06d6036a0124511ec8b4e024f19ad823e228f918b68b370493818d9146614aa08f88a3e59b62129199ec11f1147c84864252336b851f2b1f462dcbce90800847c451f21ab11ab48d5b46af232f80cc0066206650335c0d10067606830199199d411f1147c85ae462da3ff80c200c1e05b921ab11ab48d5b465f019800cc40cd706b3835e80cec0d72044da2fcc090c8636449b032bc0c3c194a08f88a3e425202528090c8676433131828243211041464089b4439821d8080c84ca025e09b3851f210e814360b36045d8494851f2252d477419c5197c06ac5e750401451f22d792da410680821a10a4638c320d05ada2d69166605a002d302d28169c327b45fb02fec0ac0056105c3a2a690b8831c9053b82e6c0a8206084209213840a580a5e04e58211c08483289194903168654232e943610cb9c65e00f36478fa3d190edc87ce47ab222dc0960094b0585825dd81c428f965b4079043b223cdd161c094b65cb08fa4fa5862e86ef038d8b54c28f9145c097702348188011d684f64e430671851f228781166c046147cb2c21649a1d841dac0e4f03b303a28630c0ecf58c383b1d1db408760258028680c24315144a5022ec13b48494468da1988679c28f9129632b107bb01eb81f2c0f9a03e403bbc1d4e0e6e03c4a3ca910ec0a1a05870c20d8a8c16212154100108f885ae462da13490d088d0e465f033281a6c069e0559a14e00b2c05e80aa108fa43172ca650b3c092b0320213c5617038fe11f48491436b21b000d9c06ec046384f1838e238e90d8006c2036b037e81c7e0e1f0723b1db847d228f90c5c89ff04fd827f80edc8764462d2bd380e3886404360016796324100511f48b5e431723029181e8bda0647813840a580a5e04e50272c0c809ed4471fa1c810e428492049581b000d840d870376038980e3806d10370037781bae2c8b462d02dcc63920b9b027882a6909d00a8604250104911be09860413027bc64900ebf074383c7d1e8cb142645f0a3e44ff828f96424b24047372393d6458397e147ca3ea591c2252c1494044c1649a3a29915cc8cd645e8e8a4753ac8c074d4b24d0f128f0b42c425a7851f221d81434c8ae0b10c83a08008a3e42d7212c009a486844685232f80cc0065e0339033f8131e8957190a01019200c907e47a523dd9094808d7045bae03825e025ec3c8c28f91e6e876445870252d2d3c100511f48b5e431721548111c07084384ac3300d8006c2036601b581b7e0dd6037701be81bf4071a071f839281bb40e1f072381544538e852c052f0272863b60c0a58c822118088c849e020922d38105e082e12d0213c40a8c0a8e027402e1d130c09ef02f8018980cac1902080288fa45af218b90bf80bf6060381901170eb18542cf01245169c31c902e8a2a580a8224241595040145af220bd504c18b9636887084384a1b000d840e3f07238a71d14bc09ca04e58c6d50bf80c0703202c3103254c6c460542d6d16b485a66189040145af215480e10870958c721b000d840b3a03800381c1c4e05f451eda2e6c10940546020922b68105c2bda11f48b5e431729834170e86404d3c0391916b686c604a7012a01b64124615968a8e408d318b45a70c6252d04410d4c788546054b30be8b690eca8b6907688317230290c94a70e1ab6bcea08028b5e431722238628030d14533814b014bc053104e50272c16b687084384a1c290d8006c206c381b401bac071a071f81b681c4e06c917610190119160c0a45fb02e1d186c0b9e027405b4820868a9a4547810c9158c0546020b020b81896092f127f011c184b411f1147c97ea18a581219094859a619d48676465f019880cfc068406ad8b374fc847dd53c7427ec51f432f866bcc4f50bf82c8d181f31340c5d040145af218b961fa30f044ad012b86248b12c0b4922d6d0a620708430421b001916a52e11f4862e453382538095006084248a322cee8423e961da8a3e431721c210e12870a436001b081b0e0e3f06e5038ec0c808c5a4298814b814140a0602820303d0c10932303b123b990ee48bfb05ed03b7d143404b004e3810b80ee288760269225dc1a1493513f2105fc02d30303d16ac853104e581c250e1486c206c38389c1c762ec218b508fa586e0c39816b6853204a7012a018b484914881871c831721c210e1486c006c3838fc1c760640462d214c5306c2d790c5cb0d1453382d6d0e1086c0071f8190119160c2b3ce90b5e4607a18214c1a0b9a558d0708438521b001b0e0e3f071d8a71d0a62316a1674062e4eeaa1901129c0b4e41a307084384a1b000d8407000703935e836006ec8200a2d7914e6053a039b01ef858f22a6a11f4862e4284828581e7487ba47af214100c3209de462d237690d8438ea140c05041e6f0401447d222a8115c075443a62186418b4857a471d21b08703c23e916bcac6a163b02e1d61188a6704a70a71d3b9e124611f48b5b4384269e10d80052c036b036dc27d412460800847c451f216b918b6b05f465f0335c0ce2067e034201a581a74089b423b221fc124c045804598101914fc0cbf4330a19910cc00662066501a201a6e0d7206af0154016e4acdd0559a2e995ef41001147c85ae462da19781a1e0d360356035bc0aa02f3a05b922e9812f4303a0203221fc113684dc433623369148c0a330330019880c6c8d3b06b5035dc19cc0cff05ef02cdc191484764fc80bdf4559c12c408b0219a4ace8476851f216b91ffc0fff07d903ecc0fb48fb7073b039dc1d5e075803be01ec40f640f7f07cf03e7c5e44842e04ff0bce45e7407dc432e0c03416e4afce42ea025e80b080b1e17dca1f29143c08b3059b011d90928867243300cf282d7212c80bdc05c617f28c001197c0cd7033f01a101136898f44d784d08200211f1147c8fff032f033a81a6c048642a8011041136866c466d219800cc406660685034ec0d520cff026922acd131e8a1f02ce212f04472101a0800847c451f2287809a4868446852342d1a1c8cbe0330019881994065e069b019b0199c069e02a80226d1566887f04932b76851f216b91ffe0b7242e901750174c097a17dca28785f3c8a06028203d391e7e84b00fc82bd150cfc887f0467a6bc823e2beb90962219a433f233fd197c06620675033682cd2121a0800847c57d3232f819ae089b443f81104809c11f10cbc0ccf06750411d090c887f04658422851f2316d143c2f7c443f8226d19ae866c466d232f80cc006620687834d81ade0cf2069d835a81aee0cff026e226d90aa0098f4fc802918146604ce031b22cdc19148ab3424a22b9830a4100118b6862e47ff8bd1512be04b0025883cfd080c865e4330a32f80cc40678034b034e81a6e0d7202a80bd385ebc0640464b018d917bc0b370559a1251116629fa16bc8c2e0513831690e388e3a436001b080e180dda072382e1d09e285f004578b5a824a42d791c7e872143600361c0e380e1b062d218605c3c86690cfc8cfe465f019800cbc0cf206850411d09a484582b5711520b5d047c451f21ab11ab68d5e465f0198819940ccb066b819e00cfc0684033b019901136887f02208411d090c84b1050f0b31d0cd418b91ffe076a578b8bbed14cc0a6a0659832d82e06a1b40c81047c42d723ffc5b4e8b1f02ef017700f948b7243562356d1abc8cbe03310332819960cd7033b019905920089b443f81104208e84864258829ec117420ae11f4ae8b1777a299c129e04a60248a1b591b5e86c006c3838acddbc11f1147c85ae47ff8ba705da207dc42ef0177016e486ac46ada3579197c066206650335c0cfc0684033b019905920089b443f81104208e8486425882879367c26bc4c7c18b91414062c462d25c0d1b0e0daf06db01c501c5c07211761019015d768c8b3ce70b5e43172154818dc05fc060522e682fa423e916bc862e43202ba9c18560c8e03230185809228b874386238790d8006c606f5837bc1b161d0f082c8a9f85af218b90c808c2b05c3a3869244e86c20237023781c6c313a147c862e47ff827dc13fe04fc04fd85c0d0fb88f4e479fa361c0c588c5a439081890185c19020e38871e4360036281afe070c06f9841651ea411f111f48a3e42d72316d1ffc0fff171a8b8d913ee09fe052781480148e09ff027e026381314098b0228a335d0cd88cbe0330033a81a1e06ac06b781af01a1404d244cfa2f3817b40bde02f70132416e48bba05d302e9c5b4e04dc4fca010f8110c2d46031b219490b402dce07d981f691f6e0e77075781d600ef807b207bf83e7c0ed487dc47a7212190ad4065c02490b8dc2e068d8706d781b700922851c023709468533ad93970c2df98200211f1147c85ae462da10d010d4086b0242024280e78089f466ba19b1197c0660068781ab01ade0d0a069d8972517bc05ee031b22dc914660ba604bd04dc8200211f10b5c8ffe07ff82298114e0e4e0757a3ac81d6e8cbb17032217c177c0bba0228a96645b942b5c0fd2ae0258f9042e11cf05ae42c2016400b220ebf4745217780bb8236611d505ae462dab4d10852085f02170b241098c065e4330a1991197c066206650335c0cf00684069d019d81a6e0d7206af0227d087c044104430b771179c05e909a105ae56eaa17b80b8c05de02ac2b5182a8416b916e485dc16a3015405b4e2dba42b481fa55b922d5d4254adc687ff032ec19743f1a1ffc2d604f18a14b014bc05310b490b18d080288fa440d82459056c11f1147c8c5b47ff03ffc0fb487b103ee212190cb80492050f01349133e8bda05ef013205b428c960c6d0fff16d181da9164c1f720b2205900edd0ffe16c42297c0a640a6716c9a253809520728074583b2c0ed88769056b2a70847d23ff81ffe07da473b81d600f640f9f03b5212980ad4548a0c5c8ffe07ff8b5941f6607da47db839dc0eb0077c03d903dfc1f3e076a43ee215a81414170346c3838b80e42072403042190114bc2d6a0557a125114ee08af241b0fff059982cd80c9486160f95056907ff01fa55abaad5a073f81ed80fa8abe20e500ecb03b4aaf88200a23e958f8881b020702078086c0438048f0247c0e7c0e86040782058122c1b4f4296029780a6282b61c76316a1ffc0fff073981d580ef407b007bd83e790fa20fa747d581da11f5e8cbb02b5012a40b220a0a2469040042d72316d08a28cd7433623369197c066003310197819d4067a0687834d81a7c06ac06b781af019e40d0a0697034ec1aee0cff1689221fc080c84b104c7a25e8135e04d045e72cac823e216b918b6ad04167e216500b2c0ab242f702dc9174c097a04c7a13384db428f90b5c8c5b45e702f3c0bd209b7451f84d1823e228f90b5c8c5b5676225e859ba8b724283028fc143e05ee02e3018d90ab0acbd0aa1047c451f216b918b6898f45c702dc917740ba6026e27e50141c0a3f166d048685c704b682d7225e80988b2fe147c85ae462da263d096204b20b8b22e9809b889b64523028cc099c0636459b815691914849445730a7e8200212f0098804064269211601056855609290b7242f704d2823e228f90b5c8bef026e225e809880b7242f701349143c0a4b024322d1c157e8652457d893a82f70b72847d242b920b25422147c85ae462da26cd136e8bab05f782dc90c6c85c605c501569190c06440a55047c451f210e84cdc8486425e028c84d9c3c380e9412341d8d0400442d021582034299c0a625a4a0c5c8552064785f4847d21548111c0496087904b004cb099f851909b78607a26ed1c5686c00dcd0caf39910a3e455b0271d631c23e91bdeac6752992c6f11f50b5e431722ffc17fcab0a0be405f1558d0e1b4b762361c129c04a8391308fa4715a71210d80094e025401b58248c23e9147c8b5e431723ff858388b27059702cbc1ce40eab075703bcc1dec0f5f07bd01ef80fa40fa603ea21f581f5c0c7205ab21c210e12870a470b21b000d840d8706c5035fc0e180e2706f9038bc20d023d44214841640ed289fe161601821181e8bda05f502fec17ec079645c3a17100be22b6a1e2d055204e50272c0f2c8f164fba821d84f1c8cd7465f0343c0d580d6f15f2a17100be879da11f48a3e42d7218b91ffc2af84505814240a140a16050b81cc80e9c0e9f03ba03bac1eb40f5b03d801ed01ed407b643dc03dc80912091706398af6914ce053104e50272c1e4c8f0e5056821d81d96894b0217027f83eea0451466ba19b1197c06600687834d80d580d6f069d8154057ca85c602f70558851f216b918b68b7245d3025e856d2898f45ef013384b9418da176caf6216662aca08028a3e45af21548111c2b2c45f502fec17ec0f26557d211c81296042e04ff07dd457500b874386238691c3c86c0036101b180d940dbb0372037bc1c4c0e2b06ef0362c0c1085f4528d8104908781bbb454782699153c895f042381090131e897703d2214044f7c100108028b5e42a9022380b882b6d0304238ad0e2c8e2e436001b081b0e0d7f036601be81bf40d9606cf037281bb40df202a88add51074080e0547899b808780a9a4228a26a814ee0a7f05cf0174019ae866c47872231c1ebc84f0065f019801e74865e0333012c0116e082b080d0401444701049088c05410ed402a690ac2ad3a17b405f10787221d808f88a3e42d727dd44f1c8cd74336232f80cc00cea069b01ab01a140d2e069d8154016e48ab242ac225e83f28048644a502878166c04d24ba48a7e8200a15481c5687164717238bd0d8006c206c3836281afe07000386037281c0e0e0b06f90385808248ada11ea22d594a3605410214820b8167e8f0e4fba82bd910ec278e461785fa83dd4100108028a3e42d722d79181ea4e44715a1c591c5c8a8f054701b000d840d8706bf81c301b940dda06f901049170ea3d444130946c0b880429082c820b81e1c8ecb443b0252c08a28cd7466d232f80cc4065e0356033fc080c8b7242ee025f80f749f90079d218600a08277e1d9684a93ae1040147ff0a709128e0a5f02990299c129c04a902540a9c1103e0410022901c981d1e075203ab01d681d6c075c475f01020102e0e8b555c8ab70176caafa1bdeaab71be50b5e431722a38170e9125038621b001c560c0f430421584191e2d5a16bcaac60607a38ad0d80070c11eda2a385c3c2d790c5c85fc05fb01901170e872146c38e1b851f222380864042e04ff2ab2836421b250d800d870386038fc1c5ca71e16bc862e454fa2a79151c2a92155202e1d0e188e1b43600361c1c56072129030b5e43172154817360a7f0304238ad0e2c8e2f436001b081b140e3f0705838580c808b3f02d30b5685af21548111c2a7c45cd829fc173c05d0030421d510e2c8b0b0361036581b940e47021e013580c94874a4599821d945942d790aa4112505c3a1c310d800deb071581509181e8b3a02b08b568200a23e916bc8ffe02a902238092286d646d7236bd0db08db2436001b081b0e0d8a036301b200dc80deb06f7838181c1407080713038ac0e380dfb06c301c041c360dc7037e03918547a2a3543bf03bfd0f040409020602ddc08640bb6054fa2a79181e948002a1215843baa2d5a08028b5e4447029cc0a74040a040d010c854dc3ff80aa429ee03f081f881cfc0eb7077f03dac1f0c0fa707dd03eec0ed88551021702ed816bc8ffe11ea2998c1e36aa06432089fc44ff28f324439021cc08742806465f0335c08a0843e150702e1d151c0bfe1597040145af22f9809ac896f02e801049151e2a6a08028b5e4317215480c8085a605ab22cfd53e00b87453f82a690a8c0a8f115022b68082488720417020bc15ec8b9a09ad0a8e02ff056485af218b9223829c743048305c0c180741075d81e001ede0f8a07d581f7816ec0c6f076da315c0fc8842e05db010050b5c85520607a182117f6108f42fa213304a3605dc02ef0104916e4883a0356299b8197c5cee0c5c90680607a98340bf8190211f48a3e45af218b91ffc295445bf817000bcc05ea05eb017b01cf40eb3075b03be80f8007d107dda16e8531c8def46f921b001b0e06d60385038b816b68b5a488e2302916660b4e052f014c4139409cb05e5812450f309f70078d21f8116760ed7443b027fc161c0f9744a5810b9459423e9147c8bb60605238ad0e2c8e2e4717a1b000d840d8706c5035fc0da006d606e501bd80da80e1605ada2d6916660b4a05a701245125c0496049582cec1f2ea9654214841641dae894b0585827f851648876078d2272c4d541005147c8a9f454f27b1d14ee08370547826ac1e3488760fcd0a5541dae894b0217045191db08f78200a2d7952948a73029d03a980f8c112c53232121871f8640831723ff84bfc8c6f03208a47d0852293d03ae03bfc2dd81056132323dc94970a4b052682938132310438200a23e9115408ab524306d446d52361c1b14102c06f98a9e9494841a12d248531021723ed8200a23e90e1896ec4360022a811560da60479810b8745c1001147c85ae47ff098b451d88a6e029c01d481ddc0f864b76041583890264608340983547a88a5e04e5841641e1e8766443b027f8129604514336233690cc00662069d833980ab08aaf45ed02ccc3cec8b5b4384a1b081c8e064a430d030ac186c0f7647c723ced0b1008b708ed0401451f23ff84fce27ee1461a1d200ef40efb077fa1024081823ed4e240991808e4094b05db018b9111c060845ed0323c0be40b5b476fa1c2910ec0d870228a1b2419ae866c465f019801a6c0d3b02a80156114ee0432153f0401447d23ff850dc8452074f01d580eb4075c42040205c121ea2aa16bc855202a102e1d151c2a6a08008451466ba33693f348cbe0331029ed2d1c28f916bc862e42a902238176c135d1439a1b001b7e070c1306a1c591c5c8e2f43610361c1b140d9606e501bd80d9206d406f90385808780b5b45ad22ccc191e0b3a143fa29dc0a8485d0026b01d2910ec1f9a0fd38114512961a211d17088e054d22a7d151c056102b1082f508648a570281060cd336c707a0c5c8708071582d6d191e18222dd810560e2409918176c0a3e47ff08f514c1a105903f083adc1ed60fa707dd01db112960401423e228f916bc8c5b47ff027f84cc60f1b451509fc41e64a7f94439021cc08742806465f0335c0ce20d3a035881141087c2819054d229dc08300412441d0109021048cbf4330a33190cc006620663833580d300d4a069b835c80d42088742a8018d9126409370475a239d50460b8742e2029fc17be07cc42b80aae87ff0174817fc0a8b116e228dc0f52862202c122c2c2b64100516bc862e454782a38152c041245c3a20bc17cc04d646e52372d0d840d87038481c4016b686460ba30a3e462da197819d4067a06b784209201e86364465821f80a340b46127505ae47ff08a8008a28a9a466ba19b114ee99da080285ae47ff268087ff012a81d1e0efe4b760712020d098361ffc052c052f014c42d2427dc43a303bc81dfc89ca10d187708200a23e9147c8c5b47ff09d4508a408aa0455811581d3c075603ad01d710ebc0408040b81228139409cb074ba1d293eea087613c72335d0cd88cbe033001a381a6c06ac06b7834ec0aa00636451982ed84f58870c470da1b001b0e06c806d3037bc205820bd153d0b5e431721548111c277f53b4037bd0df08df2436001b081b0e06cc037d037e80dbc0dda070f81c281c5c044602a882b2d16b6a69905fb0301c0c8c0b8744ef9a37823e228f908a29df9044f2252814940a4e02432908d19d484b1065f0263d0d089b3a147c8c5b466ba19b1197c06600347034d80d580d6f069d815400c6c8a3313b402a6914ee26994fcd238bd16660d8a070b0b5b851f216b916bc8a8e0816261d4170e8d8704c3017100d9206d406ef82dc9417a08f704f7825e80c420e8b474da27f808d213da0800847c451f25bb020ac1c48132302ed847a890591347a2728139622624e85160708a3273e4797a858110ec1e3208f88a3e42d72316d4e3a859402cb03ea80f148768443b0252c08a28cd74336232f80cc006ac069d82abd15648a7702e302f6815348b724f3b240b10bb80d8707d7a38ec1856316a08028a3e42d722d794df40f3303c223b1d10ec094b0228a335d0cd88cbe0330034d80d580d3b02a809a6415348a8f0547040b108248b8746c3820bc0b8805f0038802dc90ba285dc06158f368200210054dd026cd476d21e3910ec0451466ba19b1197c0660032f0333c1a6c0d3b02a809a650a5411f1147c84a404a50252c14940a4e076503b193eea0486443b033a919dc8cbe06638335c0d080d3a035881a70113c85501211a8efc131e89af133f0401535d221cc0874087610d9a1e181d8c8418133722a6910fe04bc05430114119ae8468065f0333c211410010802847c451f22d7918b68451466ba19b1197c0660032f0343c1a6c0d6f069d815404d320a9a454782a3808248b874413017c0080c8c0a443f812f017d404dc4507028cc31b42d7914ee1f9a42ac22ccc17b40b5b4f3b21c25173c98be08028a3e42d723ff80fc20eb707b583e9c1f74076c44a58998c1e3684e40799299ac15348a77020c010491074266e0228a335d0cd88cbe0330034d81a7606b202a80156117142f7e08008873021d248885af22a18151c22a045c3a21cc087405c446c304004200a16b910ec22a00228a2a6919ae866c466d229dc08300cbe0330019880824865e069b01ab01a760cff041d015400ab0840642f7012c416e48baa433508fa46f7a37c90d800d87036b01c2816b68b5a42cf14e38200a15480e10870a43600361c0df40dfa06f9015441596a3d444231f5583610391c3254100108f88c5b47ff0202810160867021a021a810d60484048501c980e54073c073f21d00113c96ec0e240335d0cd89068065f019801a1e06ac06b7834281a760636530402d79181e860845fb017c05c3c28f9139409cb072da1cb14b928a3305ed026dd17d4302a0800847c451f216b918b68ffe12e02202810160867021a021a810d60484048501c980e54073c073f21d000e8220de1090887dc20ac106810dd28f51139409cb02148396d0e58889e466ba19b1197c0660068781ab01ade0d0a069d8972517b405ee05ef0302916e4863645f5025e81466136a147c85ae42ac2134109a28b97051f82dc912f426ce16bc862e47ff0907d0b840609060b8183018340c1b075d83af80f000f6f07c503eac0fbc0b7605bd018e80fc48bb64b31043e137d0cda08a10a3713e506200234816054a8023ae0cbc0ce61199840682a902d690e1086c0037d037e80aa2159246c8335e49d48a8602a302a3c4b14842e076da68d9135c1e3144e5829780a6210ad3e8504004200a11f111f48a3e52878944d0d800d7f036801b581b6e0dbf037101049104c25360607a402d0e2c8e2e4717a2ccc0d840d8706c5037281bb40df2071d838580c540b5a43f221680169c056204ff81245399e04920a3f82cec12560edb47cda252c161c253f52a52295c336c850103d1222dc2fd404764228219c5197c065e06750101910fc121a2d7089df051b81e890f5488b70310011a408ec85814acf067182d721e690998251b078f221d83f4e9f71053d1ab6847d2154817f6056105630133016b487094385238590d840d8706c5037281c4e0df20717818210be8a51b42970295828fe10ab127f0124508e0251a0802a516054fa20dc0834269a0802882f020b09a68384038ac16b48561181f055204e50272c0a580a5e029881e691e3c9f75127a093ec0f54a4fe436001c201c4c0e2b49d90dbf03770261827c428f909f8097704c7a7e4012be09de0f45055206ed2376d0d840d87038481c580e280b5a42fa14d2926a09390181e89ca03cd290c1227c10050aa40e2b471721b001b0e0d7f037d037e81be405510565a2a7915348846020c04128200223e90b5c855205f50423d17f624300fba8913c493c8def437c237c91be686c003610361c1b1406d60371037281c4e070a071701c7809980b5b45ad218210c540b330e8482d380be887e4476da124528fe0b3b024b026991f36895f10cd225e8097805de05b9235793ee28cca0439819902034100108028a3e444702a7915348a77020c0920d0d8006c8038402d6d16661d090fd3a3b6d08648873021d0252c10740406432f232f819ae242308a104004200a11f111f48a3e42d7215481afe06d6037701bc40df40dfa082c810490aa20edb441d02118108e042405652252c13fc0b4e0248a124828fe245a452b827d80f5489770fca0263d090c8b8e033b25d240cc40661080d055204f9814782d608a6b46c3837a91bdc06c602a12385cf5dc28f913960531078f221d848780a9e454d229dc3f4e8b3305ada1c210e1486c006c3835fc1c761059486b0a3e46f9237cd1b0e0d8a096701c781db6862a04a581f912fd411460852042e054f23b6d204485313c630612045b811d915d6867243300d46842304128200211f13bf2087f20270401451f22d791ffc20de1090887dc47d484aa04ad012b81ddc0efb077fa1e040812040c0b49214c40a5c23ed42390252c0c5c888e021708ff8176c0a9e4607a10c90bf821f90d9120d50607a2f2c1e0e97ea03172114108a2843e0439021d8335a8edf42d3026990c80a1f80dc907624d1b226b8f18c2d79479a842911efa41a0153e8a9e454708354170e8b9b18150ffe03ae04158176c8f520c5c8552037d037e81c7e0551090785648200a2d79153e8a9e454782a3881cc8f045af43ff844e807e1075b81d701dfc0f6b07c303e9c1f74105605db23b385e302f285c3c100118b68ffe0439820a8096804b12e4d05a605ff99ad845f8140808e245d2080288fa451f22d791ffc22be4439021cc08740876078da8c49150c0a8f054701049170e854102e2025bc153e9059041701db1129609fe11b083cc909c823140cd608d8c211c8d87071d88e110b4c0a3b05ad21c211c2e86c0036301b581bd40491428a0a6b847d216b916bc862e47ff019011c7e8e46436001b180dc806f20384036c816b684914eea814500f988a6b426b22c2c146e0b9a03d4a316808d20fc64475a17700ce28b72465f06ac852b814b91a8c8d65197c0cd70228277e410fe100f4808908282d721978199e06ac084122dc908d0097e398f08fa431723ff8462819ac119921c210e1286c0036101b581c7e06da0248a1901125e8b3b02d301f31335a8b0b021f0114119ae8cda465f019880cbc0ce60841211a0475c18b91ffc0b5b45ad216980ac406404eea81c810f9886c2058581b801b9c09bf44c3a28180a020fc643d0a5fa8116e0450423b219c5197c065e06750420910fc403e0c5c8bff41a70401423e228f916bc862e47ff02a7915349059020c01db10824894b041d01090108c1082432f232fd0cc28cc644ff032f80cc0066206638335c0ce2069806a5019d80d4204504807a126008820937049903cc911d684e4116b2295c0a5c22dc45ff02ffc170e864045cd817401c7e84d6436006e482a905d91137e855146e721b086fb42d790aa4108e46c3837b80e240e3b116282e1d0a8485d205ff02b6c151605da42b6030ec2c142d791ffc0a7f05cf01f3118b405881f8d0a3e462da18b91ffc22a0054f22a6920b20a7703b62252c08a28cd7433627e69197c06600599834d81ade0d3b05ada15400ab08708464381b000c6c8e3f064b06408200a11f1147c85ae45af23ff8150c0a8f054701049170e882602a081710153e905903b62252c13fc0451466ba19b119b48cbe0330019880cbc0ccf067501ab01a5c0ce6084122dc908d0097e0475a239d08448b0b043f029f8201e89263f35106810dd2272813960a5e029888844444c22694229087c074bc100108f88a3e482b05b482086a25944530229c1d14874944a5827f810ec04514b0388e7820021005147ca1f003b801e481e5e07844763a21d812960451466ba19b1197c0660032f01a040ccc0d0a04cb088e015348a77020c085dd08248a7f041d03ca9080c84b1045b082b8200a2d79151e0a8e08162835408248b8746c383029105e082e06ed82f68173404f10268212c03c8411f1147c8c5b42ca016580eac078a4b69021d80ed0894b0228a19b10cc00d3b0557a2ac914ee0bda054d2835460541001147c85ae4317229b80a7007520787a5b4810ec076644a5811450cd88660069d81561155e8bda05998302916b685fc0384219010d8038fe0c5c870c470da1b001b0e07080390a0d78200a11f1147c8b5e50d18866110e6043a043b086e913960a5e03a501e300f1c078610d9a5bb02da41043420c020bc105c0ec6454d2252c13fc05460547040b141aa0b8746c38302917340ddb038081c101c7604f1056d031681e148af6078fa5fa80f1285880efc822dc090c84764675232f8338c18b9181e8bf602fe0190135c68d870e4304004200a11f10e940786082b0104910740406432f21985197c0662066b819d83bf2121a080085ae44ab0255c1d1e0ee70b6907dd40ec28a3e44ff098f8200a2d7942c02166054f22a6914ee041810c722dcd0a0c100511f485520447085dd1d3c0817024507e9d16660b5b438421c250d8006c2036601be81bf4070c037b011180aa21e360a85040145af215482dd81056020922e1d3cec884605fb0303d3f9689cb02a8a17d10df486c01c4d0b5e4547040b142340d87070d8b87820021005147c85ae462da2f380bd0075a082b05b481dac894b0228a335d0cd88cbe033001978199e0d3b02ac229dc15348a86054781049104c0406443f812f008d0108a11f48a3e45af218b90aa4211a054d229dc17360a7f0605218210bf809cb0296029780c808e3f4360038280e100b5b45ad22ccc167e8b4e0fd3a7e68121e20ad07652252c228c18b91bde8df243600361c1c7e070a41af0401447d22d790c5c855202a302a3c30ea102c506a8361c181e8c0a46c301b240da80dd706ed8377c1be407010382038dc1c76052c052f02e6c0b9c0b9a04c30833d153e8c5a0599882f416b68412456d01c210e12882e020b015e80d8006c2027881be81c7e0e4a036d013a00aa206404497881190b4c06564f6a2127813de189a0c5c8e2b4717a1b001b140e3f070b019010b4c2d6a0c5c85fc02b08190116b490f91c7f04004200a2d7917b40b9b0a8922a7d10fe20bd020922098080c865e4330a32f80cc40d3a069b950b8200a23e9111c08aa04558102008f410ca08008401423e223e908248491441301248809c198833b4100511f48a3e45af218b90aa41f70440f0219810dc0438048f0247c1c9c0e560733039ac1ce60e7b039f01d081d0c080f040b012201cb488760fffa1518151c187504c3080d8408c0b5b45ad22ccc0b4c20670320238fd0e4286c006c3837bc1c0c0e0a071581c700e020e1b059fa2b6820d00b87453f83029153e85c405cd010a415ec8c5a0fba823180e888e5e44ff87e4112ee6aba08008b3a0737a814908520856042d010190cbc8661465f019881a740d3702a802abd14ee0bb6081622a7d1b0e37ca16bc9fa7453d08128170e8e1b46c382ed88164179020588d87071da01085af218b90e108e164360036281bf4070c071f838bc0acc906805c3a1698181485f00c810b5e4317217f00c080c0702b0840b116b48d87038421c251b3e06d2036a0375c1bbe0df2070d838dc1c7606c0036102e1d1c7e0e4702e201901401c20100325230ac0c340c360625813a008c804f80238847a82d727df03174100116bc8429042b02168153e8406453b82e780cbc86614325232f80cc40b3335630400451f216b916bc8c5b431727f2d17d40bf602fe018103f7a8429042b02168153c840646f7a37c91be68cbf4330a19910d800d8706c5019800cc40cca06fd01c301c7e070a038f035e81ae40d5e056522e1d0c808b5b42d0017100c82064605b9218d918b40a33031081d11195e194a0c5c8acb46fd237ed0d8006c20384038ac1c34072005ada2d6920d005a620490b5e431722fd80bf80604060387e3415348a770fd3a2ccc16b687084384a1b000d84070c071f8391c170e864045cf064a823e228f93f341df90228a2528090c8cea4677232f8198e0d3a034e1aaf866ba19b1197c0660069b034ecd57c28f908820a320a7d1df9851f227ec0960263e0b5c8b5e4317237bd1be48df343600361c1b14070c071f81c280e3c0b87432022d6d0b880b3a032302ccc1cde8c5a0fb886ad83a2433fd38d48662066d1df98d7a04008200a23e916bc862e4fa1229cc0a740a7607ad81ef80f8407c6040d07d550bf80604054d237bd1be486c006c381b581c7e070a0248a19010b3c2d6e11f4862e4fa321b000e100b5b45ad216983e9286c206d701c80824c22381b340dfb3e87088e0366037e8088c2b2e3e7a862e463f83e981f5c48d211f48b5e431727bdd182e0c1b031e031ec16ec0c6f0f83040883d5c1ec50f6a27c6d1b4e86d443610361c1b1c06de037b01c28259c9ec745ada1810117e04960f8aa67b40a940973083908fa447ba23d9125610f84f6b0b5b8200a1548111c0da646d3a1b000d8406cc037d037e80dec05510f63a2b2d101c111a0aa4088e0218041650d828d8643610361c1b340dfb06fb84b39088c055103021ee185af218b9111c1ea442f502f5817ae0c7e02dd018e03dc08430082ca35fd0d8286c00361038ac1b340dfb0605211180a982b2e11f490220f5707b143d989ed44495822fc16b69ec74384a1b0837b423e90aa40491436b21b001c140708059f8b5b847ba1b511b0e0e2e05db0c0a8200a1548c99423e93d7408f746d321b510d800d87036b01c2809228b3b16b70401447d2118808c204124248a2a3c0dac8a9b436002bb80e102d6e11f48d7f46c321b001b0e0da60384036bc11ee901416b70401447d218b90aa416d24b81a282c142c073203a701dd01eb407b003da01ee009120c7307872361c10ec0d9b06fb81bf80e0c070a038a038b80aa20b5b45ad22ccc167e9e5b0f39017d03cec870c470f21b000d8c0da606f78362c11ee8aee0231193185af241a0170e8bf61815040142f2029fc153e920d46f7a1be1118c0aef023101b000d840d7f038601b781c3e04124920225c8151e084b02e8a301c565c28f916bc888e0214810c020b2844606bfa362d0d8006c60376037bc0e380e1e0834078d815348a8e02b082e1d181485c402e702e6817b409de062d054491e7487ba4220827ec09601aae4e35025dc4c7c2d7914fe0a9605c3a2fd8565c100108028a3e42d722d793ae0841102550256812b604ae03950395c1d1c0748077503bac1ddc077a077b03bec0efc078103c10102408180b770b4925bf9389009f70281028280a5c0a07051703c1d0ee4897707e7276983bd284290bf5077e438d4098f44b3825980bb8177445b9221fc1abc8406466506648e440a3e831721548181e907442fe0361c0c808dee06f9038fd0a840a9a4360015840e102d6a11f4862e4ee082d6d16b48b4a02d3077343bb6049142cf019011c7e9dd90e4106d646d721b000d840da603689bcd847d218b916760b3a0248a19011b6486c61c8d08fa4317224ac092286d646d921b000d8c06ce0723011911674190211f48552044701c210e12870a436001b081b0e06cc036801b580df40dfa037b01b501be404460248a15443b5004710479a11840a84748216940546159508fa451f21548111c090e05a702d690e108709436001b080df40d9606e501544087809a6076fa21d809600a1a07e521f990fd88fda43f723f7d0fe28fe647f3a1fd11fd68fee4eba232f80d1c0d3602a801fa10ff08ff347fb21ff11ff40ffb47eb21ff81fae862002be04f6834201349176c0bda0c110401447d22d790c5c85520db3072150b820609060b8183018340c1b031e031e818f60ebe03c003e280fbc0b7605bd031bc3a120b5b438421c250e1486c003610361c1afe06d0036b036fc0ddc06fa06fd01b680dec0e07036a037c820b205510e8ea2d383a740a9b45652127808881174441b04128200a28f9151e041244c30747c0f548977027e028b80b5c9d2208ba223dd11940a0a03f22188009ec85dc02ef0347916e486601ab50401441b02ed854fc14080a3813e2080288fa4248a44610a04052e0e850743c153685460547811c4082488bf22e9040142a901509117e041a125f04610af50401447d21548392e86c006bf81b300da006d6037101be81bf41059026601544397c890e0497024ac092c19ed05db07370153c9cc6437c237c91be6902245a501b081b0e0d8a028101b781b940e270717036a80c1088f342fa211c5134c880e0975054605478733c181e856105ad21c250e1490ab43610361c0a040e0b337d0716471721b081b0e0e0b088c21408cdf4196031b421fc21141005111c0b5a456521c29088c8d8704259174847d2154809228b4e05ad21c250e148e1643610361c1b140d96036f037281c0e0e0b0713837c81c5e0b3f4e4fa729015948a9b424f02bb88ba410050a940a8f057b21188209415480c108a9f4859217d10a80052e05039bbb847d237bc0e100e2b05ad22d38176c0c0f42b082a7920b2922f46c322cec8e8c36bc248c129008821142197c1a3a08028b5e4c46070fd14e6053a053b039a80ea20ea603bb01eb01eb60f7b03e10713438d08b4e0e25023e90c5c86d6071f812450c80859e089a8b5b833f25a98bdd418b916b487084384a1c290d8006c206c381b881bf40e3f06e5037c809980aca42b22190115368a9a421f01804085217b14439021d80f108a2a135505a602fe061242b241b001bde44b211f4862e4715a38bd0d800d8a036b038fc1c2c4136080288fa45af218b90aa41c1e463f03ad80b740638088e2619d22e20e2b438b238b90a040b5b45ad21b000d840d8705a502d381afe06d0036b01bd81c160df20cdf2124520b264fa11f4862e4dd5a1424142e0e9f02448245c18e611710c2322d6d16b4850205050281c16941c064715a38b90d800d8706bf84164c46c2d790aa41bb746c38365c1b960706038a02cfd23629bcc0607a158417ec0ac70dec06fb520b28d7f46c5a1b000d8c0def070f06eb054d4100516bc8a9e46f7a1be10d8006c206bf8363c1b7e070003860381c082484c2056d02e1d08508b9a05cd823bc57b41005101c0431023102a791bde8df34360036280da00daa023888f382a90179020d085f4438621c390d800d8a06dd838180e300702030e02b683776854002310af682a902238087804ba134d0b5e46c3037c81c361059083402a79153e8c0f43042176017362e1e080288fa431721548111c17b34229022a811560726074783a780ea4075603ad01d780810090f0db9a38ad0e2c8e2e4717a1b000d840d8706c501b881c7e0d9606e501b501c2c04cc021e011e911e68b5b45ad227dc0a040a0a0297010a40b4c0e9b43b02190112ee17ea0647826a80e948876044f26024228c6db11b0e0e1b08340303d0bf80bf635c7062e438501c8416b68b5a42d311b38200a23e91036081e0433010d810dc086f021c02478123e0e4e072b039ac1ce60e7b039f01d081d0c080f040b01220122c1aa30d8e06ba80c5c98490565a1599151c05a60d9e0303d181c85e40834244941c368b5b46c38323cb7342d790c5c8e2b438b238b91c5e86c003610361c1b140dd60386038fc1b3c0dda036a037c81c2c106805c3a190111ee88f645ada2a7d2a3a8649032302ce808c8913702e809de8200216b916bc862e421486ba830920acb42b322a380a9805a60607a40b120168e2b438b2361c166606c003610386c1c760e3f06e502e1d0c8085c402f8019240c8c0b3a04d5031681cde8e5a43a2221d80bb80b72435623579356a8cbe0665029ec19ae06640203221fc44f418b90bf80bf60d6d06b8d1b0e070a34cd0b5e46f90386c20d00b874304269e01736141516b505ae45af218b91c5687164717238bd0d8006c206c3836280e180e3f06e5037c81c760e16083402e1d0c808b5b45ad217100c9205f0032302ccc0ac209aa062d02a691cb48744453b821d8356a05dc16e506ac46ada32f80cc40d3a069b81540557c28f90b5c97ea044f211450882094a0c04a5b9512f4180b0ced05ae45af227dc0a040a0a02970281c0e608744472f225dc34c885fc05fb069a51b0e0d9f036901b501be40e1b083402e1d0b881a6f4214869e016b48561054d22e6c0c1087164361037280bb809aa05b9239690d5884b0065f019f84c7c18b90e108e164360036281c7e0e2f0320217c030442a79153e8546053f811c408c823ce0c5c870a071701c8423662d6e0c5c98490565a1599151c05a60d26869611b0e070a071701c84c5b42d791b3e06d406f90386c232208f3483402e1d08c88a7f153f0b5e431721530152c100b48162303d1b0e0e2b438b236f81c360710036001b08170e8e3f06e501901191e064604d5025c82e8c100511f49a110d13868843456881e048f0247c0e7c0e8631a10a3e4d12214d81ef6684a147c8eee03bd1a128d108687934305d3e147c875203ab1a12851f26854343017b343e001f44d09428f91f140fab34250a3e47ad01ec0138e681e139409cb029883a5c0e5c0f2603cd01e600ee2079424690b5e43172649d0b8205c20304818f018f40c7b03a083a181d760ebe03c003dbc0fbc0b7605bd031bc0f34908f0cd1866b033ca8d870717193b85038277d0dd88dda436001b081afe0da7241d040046c301b480dc20df2088c241640a040a0a052b81f912fd417f70bba210f8335a8b4a0cdb21b001c140708071582d6d181c8b3305ed066f910740a8f020322a6d0cbc8661453b832f80cc40d3a069b815405574100511f485520209211c422e8892b02310b3f8200a15480dcc06fa06fd026fd0aa20acb4427898782a919a982a902d3811160b5a438421b000df40dfa02a885668200211f1147c8429042b02168080c865e465fa1985197c066003310335c1a740cd6067b019d81a6e05500cb7866191b0e1118424c01219110e094a021d089f823e223e91b5e070a071702d6d16b48c0e459981680169c0bda0248a5ac115648492028b028dc112e088f0243224e911ae1eaa08f888fa451f214080f54995746c3836bc0e140e2e05ada2d69181c8b3302d002d3817b40491455921248112e088f0243228bcb5cc100511f4855206c301b481bdc0df20c9da38ad1c5e86c006c501b580df40dfa070b0154416b68b5a4c9d02d38169411744248a11c51676080e054791d285db0c0f8200a23e90aa4192f45a70124508c208bf02a101049151e2a6e080288fa42b221599151e088b0209222fc248c100108028b5e4c46063ed0954095b025701ca81d1c0eea077583bec0efc078103b8a5a4931148bfb05050295c140e0f0744dda1dc910ac085a037323739080c86c00361019790cc28708071581c80197c066205ada30391aec0d72059998b18200a2d790c5c98e645eb017b00e7c0eb602de044710f3098674715a140814ae06c00bd5236fc0dcc080e04c389bb8200a23e931b484100455022ac0e4c0e974c4522fec0852183911e718d6443301cc81cd45ece11f4988a4214863283168891e0200a23e92f66886e0437810e0c404100516bc862e4539814e814ec0f5b03ca22a6d17f60def46f9261240d800d8702b2238fc0e140e2e02d302d6d2f76303a22e20b5b4c530b5a851f2316d0c5c8bda064781901192c0636432c0307c0a1c322a11f4862e4c2322d380a040a57050385ecd142e0489079322fec2fae09be44dda2228311a8d8707170303d0bc4106844c3a38690d841b82232246c21d5c0ef62e9f0401447d261bd081c081e0437021bc0870091e039f020580e5c8bfb0beb86124137c84de4565a28dc151c0987437021b850d840d87070d041a0816460cc2d2418420c33861190ea2077603d6186185af218b916fe0c7e031c04ad488e4100516bc862e4c23229cc0a740a7607ad81e5117f618490565a10f8111617b1443b01e21225a8d870385038b8211c8b5b46478c0e8317237e92f8837ee2da4909d46f3a361cb81c100511f484100455022ac1d6c0e97423d22fec1b4c86d443600361c0e180e2e2fa3040142d7227dc0a040a0a052b85fa5103e0410022903a3c1d3c075a075b01d780ec08e9745fd85f5c2fd417f70bba210f8137e89760c04811450bb8043a0c08221f8210a86644665035788a8c11f10b5c8486433b217780cc40d5b16e5047c451f21290129404480243233a90cec8cee465f01988198e067e069d0356c0d38098f42ee17208200211f1147c840204398227908a284a404a50221d090c8cd643300ceb88aa85ae847d218b92fa08a0b050b81d380ee80eeb07ad81ed01ed407b8079321ee917f617d704df210f8bba41b991b9c86c00361038ac1c341068181f040145af218b92f6c895b025701df80ee28bfb04dda1b991b9c86c0036101c201c56072005ada2d69181c85a606478640823e228f9090c894a2e75179c43a883acc20ac16ec2ec1047c451f2475d113c84a404a505a9c66bc100516bc862e45bf82f580bd8111c43cc238ad0d800d7f037301049111426fa16bc862e4bc5a179817ac05ec077d03d9c1f7c111c43cc21f812ee88e2b421f01b000dcc26fa08028b5e482b05bb02eb09760429d029d80eec07ac03e083e2c10340b7b03ca22fec2ee8843e0565a5d910dfc898746c386e1823e228f90b5c976a425202528090c867643310356c8a9416b90bb80450466ba32f80d584546137e8acb46e7a1b186ffc45c420b2106805ad2410d169c0df246c3907487c783cd920b2106805fd8410d181e8df246c38e2e847d218b9165c073a03df045c45adc21cc08a284b1033625ccd0cc034ee080c9006465fa32f80cc00cd7066b0221c2284335c228c11f10cfc8cff465f0198819d40cda2d450400462da3ff810e6082a0228a335d0cd88cbe0330034d80d64055002ac22abd190e2f7e08f8900f4b68048682d722dc90aa005c905cb8558823e228f918b685060507052a823e216b918b68876025902dc9179c05e802f4831a8156484d14493848685fb02a380bb48c0f4a90071183610dca88f490ae8715a1b003864272813961e1208028b5e47ff81044095c095e072b81d200ef88efb0204816f80ec48ee6456b016440a04540e0830150a0c5c8e1b4832a361c0cb40cb703908640823e228f91ffe094704a585b40090c8b27073981d580ef407b007bd83e790fa20fab07a5a5b103b44164420ac10652d7d0fff0505839981d3c0eea03d603d7c0f628f6707b783b291e8e8cbb02c882b5c20ac106502810416420d040de10e6101a080c887308a308d7127508fa4715a38bd0d800d8a036b01bd01c2c590e11f48daf0b50049187ff034f81acc0bf2157f0c4b09f5067e4243232f8675410e8228c15f9187e2dca08a2843a090d08fa46f381c2814d6892e16b708fa4317218e8169e06540a3981245181e892e2c8d0401451f22d791ffc0fff02088256812b604ae04af01ca81cae0e8e03a403ba81dd60eee03bd03bd80ef88efb03bf03bfd0f02078202048103016ee05be0a8181d89129616102ce10d870e1516350b2ca272c2cd40b5a45db14c985db16688220889b82d3018b90aa4088e0320253b51c7e86c00a6481b201bd60def05ada10c81676509a11f4862e4b2022ed828e6164d0320238fd0d8006f20535a51fca71c23e90c5c8b4f032a01245181e947f0717a29ad1b141bd214d68b5b44970491831722d690e108e164360036281c7e0e2f032022ed8a404271c51f429580a581492047d218b90aa4161e4655819011c7e8e46436001b180dc807080713038ac1b640b5b4248a1258134c05f42363062e45ad21c211c2c8e1749a821b001b1406c6071f838bc1bd4064045db15068317231b80c8215aa0ad7a145814ac042e05db1606898e8ce6847d25780147c8c5b43172376c1c7609c704ff057750b3c0b5b4384a38590d840d8a06e5038bc28540608476fa2f6819160876062d027781e0e8772450d012c009a486844685232f80cc00d6f034a04ed831b4361c0e14138420e908fa43172574816b48b5b45a70323c092286d64360038ac8d8c23e9147c862e438421c251c2c86c00361036280dac0dca06ed038bc0922942a028e028e81dbe8ee643b8a21d813f40bb6030422f681916097704ef01dc9143404b004c7a134919fc86601a1515190a8ea36281c5e46c615541252147c84e104e50272c0a580a5e03b8a3b7d10ec042e04ff02ed8acdc32f835241a01198e339e2ab85666116c167211f4855204470562816b48b5b45a702ce8092286d6436001b201bd60def02191426847d21548111c07084384a1c290d8006c206c381b400dac0db7037701c680dec06c906f9038ec0922843205a702a7d153c854242a3055b108e084f84625a185862d428f913de0946477323138087c0a2e04bb811a40c58089b4783a335d0c400cbe034704f6823e23ffc0aa4088e02490167816b687084384a1c290d8006c206c381bb81b2c06da037b0391c0d920df2043d010c8125e88af0a970114511368acf022081219153e8cea4677229dc0a848578065f0331c15b6064a469d01aa00d38059c05ed01540559c11f119ae8cda465f0198819d40ce602432239d1194046604f78ee68248a441030441b00715c2ee8177c2dca0c5c86f4070b04d60535c18b90c900c8f0535a2d6d1bd486c61c2f089e466ba19b1197c0660069b034ec0aa02aca0ad815fa11ec88f7449f901483172303d28fe528e176c14690a47052ed139614e20a76a53dc29922d6a19ae84dc465f0d0f847d218b90aa40b4f032a012450dac86c00713038aca65423e90c5c8640471fa39190d8006c60384036c816b48b4e0923062e42a90532416b48b5b459d816980c808e3f4360037ac1bde0e260715815080be8505a0ac2302a0aa40da7436a21b081b0e0e270717017d0605418b90aa407084384a38590d8006c206c5038fc1c4e0e2f0320217d00bf8302a11f4862e4a398524820e8849146c381b480da80ddf06f7037c829448708470b2385d0d800d8a0363038fc1c5e0dea03202303d195429ae11f4862e42a902d6916b68b3b04958150808f48a9a4991019011c7e85610360038ac607c23e9121c133d09a80b5a847d2297828e6147f0248a42b10c5c8708470b21b001b140e3f0717819010bf8303e11f4855204970145016b68709470b21b081b140e270717817d0304418b90dac8db2436001b180e100e2b072302d6920d2303e0c5c8c6e03208505028c68a5e26bb0a3e42a902238284a859e05ada1c210e12870a470b21b000d840d8706c501bb80e340d96036d037280dec0df2071d838bc28540edf443d0271810ec092f44578118008c2142903b921de10a840a1a054d227ec09601434030424d550a58062c44f781518627418b917b40c8b0269231681a168f074331018481a36276a13964c8e0aa408ee02308150854fc23e90c5c85520248a1b590d800deb06f781c201c560b5a45ada2ce8191e054206052158454d423e9147c8498048704e3d09c209ca04e5814b014bc0771476fa21d8276a0b5b438421c250e148e16436001b081b0e0d8a06db81bb80e340d9e06ed01bd80da80df2071d838bc27a009ef023d223d91dcc8429027e025dc27d00b4e128d04b009a5047c451f210f827b088c603b9212c0131e867e467fa32f80cc40cea066d012191294226e0c5c855202a101191153489de45630322c605411f1147c8c5b4465011b811bc0ee64627013f012ee0a2e031603c1d0c4004f6434723479197c06600693833ac0d700486431b22528143c0caf0a550a3e4317215480c8c0b3a05a702d690e12870a43610361c1b3c0dda037b01b501be40e3b04ef0150818b40772423202a7d1e0e89fb0258011e9085208ca023703b990c4009770517013d9131e868e465f067e847d218b926ba13834647818211c5e8d8a037a0385814d684a216b508fa43172154816b687084384a1c291c2c8e17436001b081b0e0d8a036301be81bf4070006cf037681c0e06d40717837a80aa206084535a322c127c04a202500277808f488f6423222b29152c0546056d0af28317219240c900b5b4804060883248b5b83362198068d42d6d266a870943610e3283300cfe831721548111c07084384a38591c2e86c00361036280d8c0e3f06cb037281c4e0e2f06f50190108784c7211f4862e45a7812880c808a6b471fa1b00379423e90aa4088e05ada1c210e1286c0036101b581b2c06da07238124510f4064a4497a118008c230ea0be4269e0c5c8cab05a58329c09f011c60cc4336a0c5c85520535a2698195405f4181d04f6426e2347d0cc41a2608028b5e48eba1384139409cb02988226d19ae866c465f0198019d4067a0356033c81a140d1a06b504b6514e6053a073501d440f580f5b07bd81ef80f2887884896211f111f48a3e46f7a37c91be686c006c3836280dac070a06d502d6916b68b33096e011e9115e092b0248a1260090c8a1e092908fa4465024fc8f14100516bc862e495f04a8518f40c7b05bb031bc176c10e402a9036bc0e140714071702d6916b685f4047d23029169c05610248a2cec245e1022153d0b5e4317217a817ac063e063f018e0176c0c0a471724ac41b0e42ba12f42dca11f48e2b4717238bd0d800d8706c5035fc0da80df2070b0416411ee8b5a45ada24fc879c23e90c5c8552091a212400f700489063983c3924a891e946c381c180e140714071702d6916b68b3f456d849b4250c08f746d321b000e18106824f30a3e4457823181e7489fb025802868235284d244ed2313c0bdc0bde184f0b5e42a9023dd241a8daa453f836280be80b8746f9830290bb02a7a20b288ee06bfa1b111b1686c006c501b181bde0e06038e01c081c3c1068092ea15d8920c2d7915348b07056d01584151c0af6460522e685c3c1548215c922706c3841a00e0c070a038a038b816b68b3f4920241651afe86c006d301c7008f48aef062d11a985af2154811ec8daa46c5037cc153e8a9e453f817d0170e85d81815121c4910842b91b0e070a21590552082ca10c41afe86c006f5837bc0a842a6a0e188e1e436001b181b4c0d8b213d08fa48f4a24fc1b0e070a16b508fa43172482523d28d8706d781c280e420b5a45ada2cbc0922859e02d30640882c88f7847ba2a7d1b548d8a1be708fa45af218b90aa410ae46c3836bc0e140714071701c8416b48b5b4597812451256059e023d219011b4c8daa432a01b001b140d7f0386037cc20b21068054fa3029173617d208028d86036a037c81c361059083410de823e223e9147c8daf03850124516b4849202d001219146424ea22a0850205038282822ba473e0a842a6e09228d871b5f0a3e42d72271c11368cd7465f01ab0232011a908e0a18241f1407de08a907e4847d218b922e20b5a45ada2cbc2348890e049f82d3c23608d87071701c840c808c8f05db06088200a36181b3e0df2070d845d120b2465a0b5c8f5a03da01ee022a41eea080288fa48c9045f9125608f20248a1b591b5e86c006c381b381bde0e1b083402a7d15dc083608c908ef23171186080305ae42f301f001f7c11520fc1040148bf211e022fe8d870369037c81c361068054f22138160e11c6176c41d222e88d87083a241a10e188e1e436001b181b4c0d8b22e50d86036a04164479c2d790e10870a470b21b001b0e0d8a06bf81c301be40e2f082c8447020d00c0f430422a7d153c85d805cd9125851f216b90a6c07c107c583e3d138e089b466ba32f80d5805dc02ef0b728200a23e916bc862e4893a29cc0a740f5b03df01f080f8c11360896a361c1b5e0de7038501c8409228b5a45ada1678125c064046558a6b84f704e9889a244b8385423e916b48b5b425102d3c22568d8706f902ed854d418b91bce072108930a6b85db10e78324864085af21c211c2c86c006c501c301c5e111c170f0826080d0b5e4317217a817ac303a11f48b5e4317236180da80dee06f90386c215c9059047ba43e022040b8742f502f580c7c0c7e0607212451c5686c00dad08fa4317231e818f60c6f08798124516b686d6436007088200a154808c208bf02a110e88200a23e90aa4092b0248a1b590d800e0a059fa2bb808c410da153704014859843651b0e0d86036a037c8215c9059054fa2a7911ee883604270412847d228f916bc862e42a9036bc1bce070a038a038b8213a0b5a45ada303d0c108b2f05eb02fa8191e10744248a1d041ede07de05bb024b80be889c70535a266811368516066ba32f80d020d0f0265026dc84dc42b10e1490ab46c38236c1b0c427e21560b4e16b50401438421c290d800d8706bf81b501be410590209223dd106c2a7e0da8105911ed08fa4848862e847d22d790c5c8de707170303d17ac0b4e0847841d10a12050a14d70bfb0f3508fa4317236bc1bce07210248a19010a280a3b14d70400474781d48203410011ffc0efe07c30406820021d840ecc101a18b68acf0557a156115768c8705a38636847d218b91b5e070a071701c8409228b5a45ada303d0b3c06540c810b5e42f1017905c3c23e920b618ba11f48b5e43172282c1ebe0f6707b782e1d0e1890521c3704014218010c4209423e90c5c8d7f46c321b001b0e070806d781c8416b48b5b42d302d380c80859e0923040047ff83bdc1efc101a08028b5e454f22a7d151c0a8f08162361c1b0c0e1b0209215045c3c100520440a9e454fa2a3c20588d8706c301b500824883611ef062e4385038b80e420b5a45ada16980ac2064046478c0a847d237bd1be48df343600361c1b1406d60385036a816b48b5b447ba2d3812561246090c8406433b21988330c11f11ffc0f6b07d38486865d8303d16b68e2f46c50e168200211f10cbc0cea020323d5c0f78121a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21809 25904 == neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21809 25904 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.upC 20 0 [21, 22, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 0 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scCapC 14 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 77, 87, 105, 168, 193, 201, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b43 b52 b84 b96 b100 b103
