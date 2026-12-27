import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110511187370119)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 95118293049477))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))) (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 18143082815497) (leaf 44532435656713))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 101715094446217))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 51131384569883) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126943852662114104741478532)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 64325524299813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65425170161715) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377182341)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 137221566956385805480247430) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 128107668906121)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 42336231399437) (.fork (leaf 100344827939109294114947140) (leaf 1695823)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 131405532684431)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 134704470319253) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364353055)))))) (.fork (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890961569) (.fork (leaf 123709890896033) (leaf 123709622460577)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 148707174052606756505026764) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621139033) (leaf 70926621122649)) (.fork (leaf 70926621024345) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607285) (leaf 68727732084797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))))) (.fork (.fork (.fork (.fork (leaf 116061638510497148659695712) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4260167))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))) (.fork (.fork (leaf 4260185) (.fork (leaf 4227421) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4325761))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4473317))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825564750) (leaf 14228217940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 98967589650476) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 113263120072776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))))) (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 38924746820) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 5702213)) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x18accc58c0ffe318398acc0e50072903a401dc80f740fc6c6010ffe07ff83d191e9ce2b57161213530fb414451ffc0fff316301fc40fe40749077303d3c1eec0fc707ed03f6c0fd48eb644a398baca5c08a3b051f0135afc7414451ffc0549315f2135810cc0a3e03290329ca0948f8b438421c250e148e16470ba2bfc0d420d4603520352c1a9c5bfb46b381b700dd20ddb037101bf01a8e0de6037001ae8155c0aaf02a414a547cdc14451ffe62b56d03a1445c56a8cab026a627d87ff03f681d6c84d6043303e2d15fe570245575bfbb15298ac909ad87da0a228fff03ac83ab80e9c0751072d81c481d6e07584753032ac09ad726e0a22862c47ff8237809ac627e451f0148469508cab0328832980fd007e907eb03f5c0e480e4a03a203a280edc0ede07a303d1c1ed607b603ef03ef818f6d745038523e1d0d480fff314022ab86fda61fe1ffe37edb7f75c53423ca144518ae8ffe3129188090b040b0602c2016140e420e4603a083a181dae0eda03d103d981f7e0fca023e011f818b40eae44a3980410ae4559d42c00e2950a540fce42ac1566d085c04300803232b80d0a068a069382a59c3e6c4be08008511451f81360c468e23a18bc9892108140ed7c44957bc455702ad8156e1dca2023a11e59cca620b47df81f9008fc07ca651ece5f8200211e5101c080f024001207108d88b4af788aae055b02adc3b9456dc9f6d04a40713838a80e60076203b603b9c0e9cd3d0c02131793108a12901c4e0e2a072f01cc00ec4076c077381d39c0208aff2ab622be8672405580433133343b455ef1155c0ab6055b87728adb8404742eb07f2cb7f6d746475ba1f390af408669af505117062a13d81c5e0719073703b180f4207a903a8a251c6535804211bc093f0218e1f182960181455fc14451ffc0fff30f101ca00e90077207a703f180fd4e1e5451f52e08288b831514774b82080084794288a3ffcc3a8880f0240012040e488e4b0395032acc01a84d8adb90511462ba3ffcc3968632063301fa1195639a6c18b0fff30e203f580e88076e07a303dadc42c14451956616e30dea1d84c18a84d8bfdf051170dca1e604095831608f2851170da223f877c783160a22b47f3062a28fc09b01d15094587ad0c32e1a9030ce021e848568e6603bf01de00ef45147077b22adc15fc59976b6b82abc77bc3a5c0f540f7a07e589fa3026c168118aee18545fd02fec1cae0e9703d503de81f96604d42b91861d155c0ab62ca287ceacbaa1562ca34c17c39fc21f40d48185e10ae40aea2ccbb49ec155c383f51ae26c298ed46c28c2e6582d2ccc15726cbac2ab8155e05582b6d97291c09c11e50a228c5742c102c18160e058402c2839180e820e86076b83b680f440f6603da01f800fc80fca023e011f818b40c5e1c6d9852d0ae461521c5307c282ac0d42d10f4614c03e8a2bb87d7c14aaac7583f4c22e07c2455b95b5c0f948aaf308c811c911cce12653a9216811ffc065e465f232fd195c0658032d019581a1c0696034301a500d303884054b221dc10f405e445b5840190b440b6703122119030b414451f9c9dc9585317cb4176e286329dda28d813d407897066811603e8c199161be332e0ab060fe1c5601f2944462216308683f393b92b869bfc16104432f232fd195c065a032b034780d0426e66905044e443b821e81df6dfe042e8b23a9870b2a882d03839d0ab00aea057383f390fa2d3d603e52e17461c230dc4227232b80884066e03428c6d870b2a70502d10622026041f09156e56d703e538385758a9d4a0a228fce4ee4ac298176e5f2d143194eed146c09ea306697d250d4206f1038403ebd509c870046a58377eca057cd50d420ddb037f0c578167ea7032f8ddf3682d02315d1ffc607442d202d28177605de05df02efc1c960e4e074583a380ee00f4b03dc01f841fb487ee0317181dd127e609742b9010c4c15007c4455be0a182ac02ba89d8e0ae707efa1f31a7ac3e9e0f88d6d703e622abc9f224eb51b8921979195c0d1bc10b608f455702abc0ab007cc43e235b5d0af01f6a08f28431303fa32b8199e0877021e0a094120cb501089d0fff03e22d2b40f9884441120ceb68200211e50cbc06640227211c9107e092b505f07594c87955bf008414450b408ffe3023a2d2c0b4c05fc03950395c0e940e9703ba01ea81ef40fcb07ef01fc5c0be857230269804475bc1445c0b40eb744a3963df00842378c09aa840421881f710af00aee03e323ead0ab0052a1d188175853fd6679155c0aaf02ac01f39adae1f1a080085a047ff18035148c0a47029202d381c6c071c039c01ce81d94079a07b383dbc0f7487bc3013980a1c0588aae0557815600f5c8f5a6c3c56d7b01483d69156f65d608654f3aab63804e0ae46013446f024fcc03407be5a3b951cd614c0aae055781560699e1eba15d4347707ad351cd156e0aaf2b6b87ae8288a3a99128e58f95dca02aba820410010b408ffe2fe821290129604a60713838a81cbc073003b101d900ed80edf03b923b9cbff08aae055b02ade7d7d7fa50ae45fea6feb03b39444622162ff717f8010f43aee70d2108f0775a2ba8765d63e43a757f980e9cd5a9b1f3093f2fec83b2d0ab004322fefdfd1ab260bf7823ca19c1323ca73d465b824acfb7429e8bfa60ece4557810c467c37f46adae85780ed5043112f71f910200211e51ffc5f8e444f0227c08a00711072f81cd80e72074203a301d211d2c5f952fd922ab8156c0ab71c54a39ddbf6a893f021917e5846fc14451cb68947a0815f99446f024fcbf580e776fcc384782190237d0cc886664657032dc1a3c06702fcd03a69614c27052034a144513ce09ea07352ebc8733c2baaaf0563e472dc10c446ee970b4ea505721c4d839dd0ab0389d421915769a86c16850c58dc9b446f024fcbee28bff0300031d818ee072c03a617e01155d667abef6d84807c721560b338a0f6b33c8aaf02ac03e791f1cbb4553a8235bd1a8c0dcf4197051147ff173b4b33c8aae055781560ab765e7e2f8183e6d1c7c0ecf07af039ec6a068f9f479d83e58176e384929dda28d813d4087a077baa18cbe5a5f3e2fa4a1a840de20708142721c011a960ddf059f22cfda5ec1f260b4286fe038081c103ffe0bf65a9109c0c447e8c2602e60c4fab4217c6cbe6a86a106ed81bf8167ea703058d5f26837881c20509c870046a58377c167cd3c5167f06dc46dda1a840d4806f10384037fd427435781bb65e88445f82cf9167ed5f729e2a26191c2c8d4b0d89040142d0a205c0a5c0544454721064be1a86a106ed81bf8abee0bf645cd223f82d0a1b680de20708029e2a1391734070048062352ea46c100508f485a1431623ff8bdc6882b071581cc41d8e0edb07732206c16ae076643bb2888c442c0bb705fb22fdd4846b84902f70191047700c7b4e5f21c21120e05940350a8b187ff17b6c1f168f8603ce03d6c7026b80a1f1f047a4288a18b1bcfeb8302f63a16181f9eb31e5380a2edc0a3c0ddf48062352c17b40700043d044314e061dfa0802847a5c1922edcbd7a8917020602078426c2114aa37047a431637a1509f409f6027e039bc090c04880637814450862087a185301de1705a89ea2f508b26cbd505e97bac905a1436e236ed0d4206a40378837fda78410050b428a6f029c07d150d4206a0037881059587a16ca0802854902a3215110a5c0a5b2f4421a840d400dbe037081bc4082c854804251cf98355035f81b146e2a0802847a58ed3787c114e08aabc450431a77104014288a16851ffc044a061f979300e520749077303d3c1eec0fc707cda3e2d44462227021894b810a3c0a36082b83edd0b220a6e28c122cf93ece855106eda1bb91bbc86a106a301a900dc20d8b035401be0bc9abaee42e48212810d485dc4efc010600b7204c8760b52443c350401423d374fcbc788827021c010e8122e048c0206020780e3c8e3e508a084d8aa49546ebc588e76079b03da81eb68f5e5113883b51a9e86a843d921a840d48059106b70377aa27c100508f4de184453822a809140916073da1cf1bc3e074042c8829b856f437391b9e86a106a301bf80de40709418f047a4316378190b100f8647cb29c051bb68dde435081a900d4006e10378836ec211e1e1a692207d88200a1524bba6383f43ce0d40d5fd8a223110b035b91ade86b8435ca1ae90d420d4603520352c1a9c043106ed81b881b9e0d4706e381b801c2e05482eea217440f8285912eee02ae80f80ab5402ba172cc082c882e1c830ed06e4e41685ba2cddd6429c82a9c4ce8ce1e0b38b1ba0aad20c50c59047a43163753909f409f604fb813f0090c0488063783cedbb20857403d023cf914dc05912ed00ac480b42ddb5435081bc40b648a5b02a2236e910f40d462a3d07788200a14450a9206aa06bf036281b3406dc06ed81be40dfc054642a221671167c8bf7441b0296c15960aca028f560982a48423d0de286f246f321a841a8c06a40355036280dc40dbf02a4015510be8087aa907040142a497595bae085da05d78423d221806f14379237990de887a0421881a841a8c06a406a7029b80b2256ff036e01b881b9e0dbf03530167115148548029702b1c56a8105a0b4287a0453701644562404312b7f873f90a8c86dc6e718dbaaea98a22c0f4085490225029b80b2228b14350835681b7c06e106e3037380a900aba05552ad50447c423d0de287a0435081645458d5b5cba8a07c842ba010c4b9663b4112de896fae4e41f25ba84568446b905da05d7951f4847c10050b42882b04a7812a41c560731076383b6c1036041005ab83b3d0ecca216111383b5914dc05912e8c0152408945d2253a8235b90d420d4f06d7814c9073411e908940b3e68c127d9d1bb68bdf03508356874c6a2bab9eadd082517054906b7235bd0d7286a106a30352c1bb606e20370016710a9023b842f705548288a152408945cfc428e025184ea08d6e435081aa81b14043e13150511525fa5f5d3ece86ee451b017d161cc112817ec854642f7021a9477006a84bda859c82b90a101b9c8599c19a0a10c4802e23812e59dcc382ac5cdf8350835180de234ef5d855cd26ccda19590cb2865c46570196819740d2f069b81a446682a381b93933416e599730d47028d1e434821a45195c065a065d019900cd2065c0200372e023cc100108f2dcb5465701958199e0d1e2e4e21a6919740cce02392239908ad555e1a5e5564b9390400423ca34d91a6e869c46570196819740664032c8335808e48877021e0e23040b410c4768225bd11c08cd05b9388d365d648d3792da375582649716db91a85722bf622ab8156c574611b7aec644e0a08661fc095efc7554100508f485116dfda2ab8155e05582e3fa10e008740e26438f238f9128f5e5eb8ea5c73039701d700eb40ea7075781d480ea8b1da1d5507312c7c8e9e8200a11e90a22854902250251cb1f2882a0245024581d1e074c040f824380e788e7b4d84a1bf90d420d5a06df01b84111e054842510ffe039481d241d6cdc542dfda2abacadc3ffa96243ff81ffe07e803f481fa91fac0fd70392039280e880e8a03b703b781e8c0f4707b581ed80fbc0fbe2e00a3ffc08585c00446f03ffc10cc232447c3a1959195e8659465b21971195c0658032d032dc19740cfa068b834bc1a740cf60334834dc19de069113f017085155f6ffe1ffe0f976ae495710426c28391aa31705c1ffe5715b33b0511462ba3ffc0ba20bb70847a1fb10de2a5b403508d9c41ace5baa44f3013d00f288f165d7fb038484a08aeb42c50634acf8b7f88218875887ff96d3910cc37ed1f0f051147ff03ffcb3d65b4e2dcd01fa40fd48fd607eb83a281dbc0f4703db03ef80eb08f97600b96e90b7b007ec44f596f7dab92a70504330dfe1093cf2c61ffe57bc2aab221981f0eba5705dbab33823ca144518ae8fff11c095d14ab920f876bde1571074ae2136141c955596a8c1b4d482d08c910d4806564657a1965196c870a0657019600cb40cb71063a33e81a5e0d3a067b019a41a6e0cef0378a9f804b6806a106b396ea913cc04f403ca3039c78b41005b5b6047842a322a390a70710e0a228fff051f014846950b7ec6ba281c29ab9219e31f0f051147ff01524b6d607f103f901d241dcc0f4f07bb03f1c1fb60eb647cda251ca1c08a3e1a54341290ca40ca7286501c210e12870a470b2385da5c0d5c907c5a1a841a8c06a406a5835380858205f06b381b700dd20ddb037101bf01a8e06e0035d0152294ac11e90a228cab2dafa1228122c0e8f03a6039ed719234d06bde57f58288b6d44b6b4894729965b5583ad01d481d548ab62bde58e98288a251cb1f2d325ab93075c47cf22adac7cc14451ffc0fff054b96cfd0bf8074c03f923f5d0eb88cab200b963e5156e3f821f1d051147ff96c390c9c0a3e1a5436c6919560fd6200b88e04b658a7e04667a19a5195c065a033701965d9d54ee910b62324432b232bd0cb28cae032c019680cf80cfa0697834e819d40d2e0334833981a6f6ab61ffc0fff03f881d241dcc0f4f07bb03f1c1fb607ea69702219aadc43ff81ffe5a322d1b96bf40fe2074907a783dd81f8e0fdb03f523ad9820e504507c5b42f297043ffcb55007e907eb03a281e8e07b607df01d61a774c017042d8219846488f87432b232bd0cb28cb64657019600cb40cb7033c019f019f40d2f069d033a81a5c06690673034dc19df6b2a08f48fff02ed0423d0de286f4491da1a841a9c0d6706d781b700d4c047843eca437c08d2246e0a2285a0462ba3ffcb55e07ec45db827ac0888087a1417a13040a14099a44cb2e03017ac0977025a02d3d0c6884da03ca2dfa41e2c8c0f04ff09be91c0896d00888087a021e0a0bd098369120a22862c6d50218f018f40e8f03ad2251ecf741445b53687aa03a92251ecfec11e90a2285a16d3c21478147e09470250825180e5c0ea7075783adcb472891b600b829e8156e0d6e435c2a1f40d4206a4075d21b700dfc0de611c08423c2efa8bf745fb210b00a8c9b43151d0401423d36908aef057bc2d34a20a8114c08a70397368e914f45a6a4264d98eacca8e9bac7c83a9c1d5e5a39600b9690d0cac8caf432ca32b80cb0065a032f019f019f40d2f069d033a81a1e0d2e0334833981a6e3712442d821e809820e9f6d2483ae9176e55110ead238112da011100878282f42854d8691925512855b968e5b47a8e9707e5d040ad1d141017f083e1a7f081cf21d6e3f840ea90fff039883b791d3cc2f7b1f30fff049d89f81199e86694657019680cdc0659034816869b4448731076f23a7985ef5cc60c588fff2d0aa18f018f40e8f03f4b67b83ad43ff80fe20eb6608388c9297043ffcb41a8e9703d503f2c1fac8eb7682057788288a3ffcb3fa5a0603db167d909b15c7eb40659f647b559ff8288a1360af788ab79f530e762cf70ea7823d23ffc12340e6f07a3a1d497f094b9a1ffe59ed074503ef84648087a1ba221745b9ad4102b98c8c90b2194e0a0802847a4288a3ff81ffe082604138245c09180e4a472781ca51cae072c0713232ac128e40172ce7a9f81199e86694657019680cdc065911920c77a9c1567241c7c8ab62bde1547d10cd54720a22d9ad072d227acb3848ab72bde59c19fc2071e855b82edc703e551242160216c464888ef4657a11880cb0066c0222021e8505e8e2e42850c59c125e8b1e167d238102220dced7682085b119221959195e86594657019600cb4043c043d163e9417c24feccbcd4802a342baac16c100110bc085a102d0431a4f704312a89551c8288a1cb9af78094704f594bd17f095fd60e78a2290df2366250859643a0b42862c423b2359d1ad48d6b435081a901a9606f106fb837781bfe06de084782cf917ec8546464b82e685f3c3ff8b2b207f1077303d3c0f740f7607e383f6cb2cea83b696183e2db05b4b161ffc595b449f9657ca770843207c5b42f11bb43ff8b05a0f8b6c9ea37687ff163e475b41445b1e85933446f024fcb278593e07cf01f381e760f9a2ca51652d09b08d720863555a5080d5652c17a2bb83e4d61bc3e34dc49691807dc6a4802bb87d5c2cf9a5ec2cfe0863544a0863643a080085a04292029280808040603d72d1dca8bc9d4aaf7858f66c9723a99ab6363e6afd858f903ae01d681d3c0ea7075781d481d6e04442c8783ae9b23e087a29c135488288ad1e54648885b05db832bd0cb2d3bb432c01968505e89e70675033980a1440220ea159092ad40cf844702177c602631dea00b88e044648885b1da081959195e86595417a32b80cb0065a021e021e81134050a9c83051144a3d73182bd07dc8767955aaa8b42a5cb13c855e2c7195ef0b1cc0ea603ae01d680ea435132aab22198441c1d520a228947057d5731820021681127e58d84523814901ece04311d18829ecb1803d6a0862051159d60e8c4b17058c6451f81360b196d48e2c661532ec1ac2bdd216421e84856877803bf015f2a53d62fcab7658bb13f6955597198e1f615ee87c6a9ba8af72971352387c7552386682387daaad05fc03ba01ea81ef40fcb07ef0d68d0cbc8cbf4657019680cac58aa1a8755568288a28fc147607dc45770c64d699e8dde5a4121a900ba234c1776f05116c44228fcaf7888de049f9625808629b12080085a045230291c0a480eca03cd03d9c1ede07bc1a3b94f381eb4d878699f04004288a1681b0ee852407b383d7db0fa0ea644a3956c6b98d61e908643a315d6b0f5a50f8a15e03d8d61a91f960fab6c37224fcb04407c650f8a15e03ee414451d6e89472bf65731823d21445b078893b04a381284128c585803ae01d681d3c0ea7075781d481236d5c403aa35fb2bfad6109b08e8a7a1d8c810c87462584a2add960bc4e0a0a7f429514b8c614c3eba0facd828507b05781f7528286c17a15e00fa08431afdb58212add960cc441c079c1a3cd556ac033607911bc093f2c13160c8b066220e03b357f48219514782bc815e06640d82903e02ec64086426e61d18d1c89a3cd7ed8295010caab941f59b042857807c7210cabf6d532d76320432a9bb581b43ae215eab98d56ecb02e57312bfbd346aab42e2850af2057a1d8c814a81d74d57b53730ce950cac86594657019681a5e0d3712da33b6876b03ee8ab7657f32bfa2ec64aff60f3e2aab210c8ae623aae0a5457f742190e8c5c3755cc40ea40866aaad3b7a744f57ec600b810c411bc093f2940a83a941835a3abf495f99afd156d271468558043355b29c5015f850f888558043355a2abe1b5ce515f457da43a501f19af8b567eafaa8711038c83918ae8a1c7aafa2874103e135f16acec100108f2d7c8444f0227c08a008fe2ab72219aaf055d191e6e879e42ac0219aacdc8dbd0ab0086613f1a160069408e9aab37051147ff81350147e0a3b04d781360af54579843910391c1d0e0fbe43f083f2c1d5ed7316ba4d7768200216811ffe0a470292038d80e380738039d01e601ecc0f6b475335cc5ab68857202ac0219a9e746a42bc9c1c8138fa859111d886e187ff95e18aef885fc072b03a580e9807a907e501fb81fae875c6bbed73187ff81c501cbe0ec6076d03b790ee0077413a735d1abbb55dc4adb80fff2bbb571f874b95cc475bd5dcd3f90858048571fc84d855731862ba3ffc187e575b4319031981c960e8b074701fa10eb2d731457d015c815fe0fa743e2214a80ab005d604330e8c453fc100108f2d7282b9815d0dae76857204370315dae928630031881d280f8cd59f42ac014a810cd55d63b941dc918bc8e2850ab00866ae650fff07eb01c900e880f4603ef03e1d10cd5c7a3f225731075b83ab80ea20e5b03aa2d1e40ab04ea9759f3b9485d3089e0388039b81d0c0e97039e215600bacede614f4570a0d8503ffcae4287e96b81075a87ff95c5010f43bfaa774893e13f029640199e86694657019680cdd4a0a1ffedfb6aba05702075701d441d4e07521c5015b5ca68c8aaf83c30fff038801c601c6e0724439301c49714701160a228947057fd30a823d218b1127e04c92b71216200e44048904d5087d06a3485a146eda377d0d420d4b06ad01b840de207002b148423c17eebac51b8903e5910f428f51a77877e8288b5b5909a804d80e7f15b6d10f41c5aa4f656d842bc251b91ae22a5d8ed41358ada68718ac970400423ca21b8acd6062c6b36a15e0abf031e502392118810f40ef76b58a1768175e108f488601bc51bcc86a10352036280dd206b806c381c284ea0098618c99522c167cb5ac42c9269b8288a18b1ad0807c852b583c3d0a0208762b4ca1a841adc0d8606e3037380e10275004c302ae8ad360c7b42f3156dc5fbcee640b242b7e080285a142a4836bc0db806fe05fba2fd90bcc0bcb2b45888fd173418630a8905114316225185e4aa8b1435d21649204c16850c58d673435081bf862bc8bf745fb2bc950bcc0bcb035c21ae90d480d4e06f30385de0dc35b80e10275018c9a377d1a97542a758a37120f93051142d0a2a5c6ebe31da44c3015e0150e087a077d2ccf963ca256b03c42140410ec564f435081bc40e1020c746ff2b40d1a8c05a806c5884990bccd6b21b1406fe1ad6288745fb411e90c588549027d027dc09f804860244031bc135431e51d62823996e2408ab079db58bd0d4255f92b132423d0de48de646a301a901ab606e206dfd62b82a4835681b7c06e102a4157e90802844a0425088f8355035f81b140d9a036e037281bb606f9037f02fdd17ec8bda2b0c06e31458c10050a2285a142a49581c0f408a6e02c8948ad0a88859c428f020d816f40aca05e7a2728dc5416851a9486a646a5835380dc806f402d922de80b78054442b4a29b855dc71f43d0415e03d042abea89416850a920af7059f22cfda78a858c038421c290d4206a406e501be40dfc0dc706f302aec211e351f05fba2f3d14b605bc0ad3051142ac039fdabb40e5b42bd55d282d0224fc08e0d5cc433221999199c8a56693309471dca3f988288a396daadc0947a615093f02190c464238c3ff81ffe23651391ad4f83f5435b90d7086ba435081a901a9c06fe06f30385d063c14451ffc55b51fb750bc1f170dfe4c44898e8655a7df875322bfc7ad556bd1d4c857a0f630400423cae28510dc55a243a7215e83b5411e51a3c8690465701968087875ca713a55702acdd568875ba2be87d5c3ab915f41f4608f28c574295155f1160c058402c281f9018b40eae42c003f3910f40ffe2ac18e3b90d0286580343034580d280a96455fa18142f243ff84dcc85d4068f232b80d0a0d27636b389e2abb03adc09ac3a3119d6386e82c00135874623bb714ff3a3119d6311383aca15e83ed439dd15fe396e0e9c8aff1d970eaa42bd07c99a89a2be80af41f420af01f2608008479468f21a410d228cae032d032e86682866403348197008789e624f2a241a1ffe551c449d81278127e0a2a13f02647867580669432d01964aa780fd6072503a281dbc07b607df0e760aa7a85d104bfa13016e52664a10f4dd12a704d53969960e9eaa95954d51cec551e1ebd047a6a97a24581d2e0e7b5cec34d0aa8b2ee50724a8eb773b10401423d2209c09180e572a8fa9b99dbb4423d0e4086f24e3ea351837155469c09c1445a7783a9e09ac9b1251ac1c820a228e2644a381324e38414451d5489471fcc530a843d3548aa789541d1bb68ddf43508352c0e10070005fb353a45fbc1685167e8b3e58c982c780b240b26084da94f576ca86a406a301a840db20dbb06ff01ba43ffe223f45fb216a00bd1526e6a44d479437f21c010d420d4b06ef94bd859f418b10bcc0bcb063da17b00b4285b2488603799167c86a40593109b82d0a18b10b6005fc05ff02ffc18ec0c7703a601fb80b540c6b2a5995335a99485d16e770f9e68a3888a47c74cf846e24865e46570195863bc07f44627a1c110e0a8706470721a841a8c06a406a5835b80db006ea06ef037fc0dbc2750a95d0ab6055b83e791f1cb85a6e250b3f459f22fd9163c05e82a5303e79a28ee1ee08f2847a5b8933ad40cbcb85d065703e39199e549b458d35d98200a11e50a92058e424702419110e0a9f45330151130c6151a0ae827724f430aeaa58d0ddf29e28b3e823d214450a920a0702820246d0b1c0b261677047a4316213e809f80486170187788886037997006c64e1796bb0a50dc2750080622cfd17bc0bdb6257040042d022918148e052405250292c0e38073a076501e681ece0f6e07b783ddc0f780404020302d18a85884d6a8a70479432f232fda89a8cae032d0221c1a1c0ccb054da1258239551381eb4b4ad2a2507ae93a80b3e857553ce832f232b80878401a08f28c574222125a5089c865e465f232fd0cc08cae032c01968196e0d0e069b019881996067e02a7296d017ac0634421e040199f1604960517211c946ee89fea197051143df21358a77e53fe07ad2d2b4156e0bb703d72efd19f2209e704f503c7d1e16887a03bcaa18ca8280bf642f401110141e89021ffc06fe438021a841a96070806ef82cfd167c858929e283d7d08b053cd186c232b80d0a068a069382a590ac486080bc90a7a29e722b9c1ebed3d603d7328e99f22087a023ca315d08884969422721979197c8660421e032b80cb00cb7080333e2c0ce40676069b019e40cfc0496058f813040c68b88b44cb227f8096804bc05172136818fc26fa156c3874510b0888c0bdc386917ed0eeb42c0074e9d188a7b823ca1979197e8cae032d0333c1996043c616d047a43162163016340c7b4595091b8288a251c614c3a9a128eee527092efd21ffe0fd66ff10ffe03f881fc80e520749077303d3c1eec0fc707ed03f6c1fccd384075b21358a74c539629d20f9b8288a147a97043ff8a7368aae02ac0415c2118208e07c5a7852916c10016996840219d614391a5842abc699684422970214451ffc09e704f503cad0f188464026b012d867c2371244bda197912b4d4ee0a2289eba5c1051147ff024ec093c093f0513028a84fc08ccf4334219a50cd48cae032c01968196e066e067501a4019ce536a297023f9913d63ada0802847a698294d01155c055829a334cb0a6ae530a44530229c09140916074781d300e788e9b45dbb8658200a11e90a228827048b812301c9e072c0206012140e3c8e5a471f26a41176e09eb026c37fd83ae01d480eb40ea7075783a79c1c54cc81d6e075903ae01d480eb40ea7071303abc1d3c072e075522ad873b0d33ea612532c2994a1cb00e983b941f3d0e2b03988ee50767d4c55a6425325472bb9d89dca0fe611f2c0f3ba0810401423d22298114e048a048b03a3c1d2e0e9b5c648e1950ba2f2c608f4a365298714c29091409161a680e7b8288a1c79352084d835ff3b9485af0e4e074701ee076ae1f320b408c57454b82abca5d685de05df039381d1c077003f081fb80c5c07596763d2e682c902c99db2c11e909140916074781cf11d36b846455b82eddc0fc21e80982044404cb225a9a87d0b81a0808ab70f3933240eed07f442be07d687ff03ffc0fe207f2039481d241dcc0f4e07a781ee81eec0fc607e383f681fb607ea6960215c81354283b47ff14b081ffc33ac1d1894b054dcd47221d6c857a1f6f0ffea0b50558282d0f8b8288b45e5187e5272451d014800a420ca7282521c210e148e16435081a901a960d8a036e01be41a8e06c404d503ff8a5000f9b6944a2ab80ab00f8b4200a16851ffc054902648261810f407815ad622f39a52e0b7a0fa6a0d582d0a1524efac10050b42905a286f011e13c34d0d3020b214e0688c0aab42e48be699d614a05093c27e04c8f019a50cb4065963bd23816e770aaf19f08ceb0a4f4893f1d62b71287ff03ad97f000f8b48602416847024081a1850ffe290a949811276093e049f828a84fc08eb66870019a585d28f9b432d02ab867c2272d034831de826b1487d1ffc0549291e29d411adc8d6f435c21ae50d420d4603520352c0db806e206a3837980dc00548292122ab8155e055807cda3e2d3c348fb74200b48a4e3ec3ff86758522407cdad2c14dcd476e1ffc523607c5a1560763226e6a3a30a7a07ff148a1155c0aaf07cda4230411c10570f0d23edd0802d18245371f2e87ff0ceb069600f9b59f08dc490cbc8cae032b31de8288a3ff81d6c89471dca10ba51f368aae19d608e04bbe414451ffc054902e8947551276051c051f8251c128c2750475b235b91ade86b8435ca1a841a8c06a406a581aa81b140def0371037980d8806e002a4013581ffc51d707cdb476d155c055807c5aec110b428ffe28f3026185c0685b902ee229bc0b921dd50aa90ffe07dba16850b220a6e0e3ea15510b92099e02d9216e5701cceb0746234b0457551c885578ceb1b9dc3ff8a38a0f8b42ac026a81ffc3b191d189472115d40eb667548eca87cdd438814fe8a577341051147ff029e809ac517a07cda8d94411c1057111194679146e3b054200a14450b428ffe04d703edd0b220a6e1d7734609167c9f6744250376d0ddc85c9020b21a841a8c05b2443b077e01b0c0d8b02dc826184c7c3ff880ba86a4037c01324760a8fb74200a16850b220a6e1d7734609167c9f6744250376d0ddc85c9020b21a841a8c05dc443b077e01b0c0d8b02dcb23b82a481644167c8ddb4350836f80dc2054838fb0aaf80a1051147ff0d2a01fccbb0544c3945881d6c89471dca03e6d155e34cb42211458d144c0a2a13f033e440cd48cb70673a56d84d535488288a3ff8127e04c904d5144f1147e514528a383e2da2aa0f9b4557b54887ff01564411c514e435201c18a212315a1bbc070a059f22cfd164e05941c4bb80182ac0ec65b89c3ff80ba2177d07cdb44f81f16855856dd1e1451b0908c87ff14399a26885d10f0a25df41f36a361444704004288a315d0c588ffe287c9444d0d48070a202ea2ab846c2b4be5ad1a11089f220402032f29c80195c0672069b01304a1928a0e04cb2266909700bd60795a18d11436063e18f70ffe06dd81c1818ac862a461394415155c0aaf07cda3edd0b42b32a4537212787ff0d2f96b46865e4657019e81f6e8c360795a12e0141e046413af051142d0a18b10a92051c04a309d411adc86b943508352c0d540d8a037c81c100d880c5644c314395701c3ff9d6cc16f282349c144df8ebae0b40bb0114fd0ffe1dca0eb68200a168546c2105a0f0d211e1a1a604165b39a14e0a198888608f48549045b811781236858e02ca0b3a85bb0a8a82ba08b6826b3b10823ca11e90a2286b806d581489140ed7660980897f43c630138762a846a1e57051147ff010b00862085b200b88c911d6c86564657a1965196c8947208382bfc195c0658032d032dc0cf00cfa0349033a80cd20ce6069b833bc4fc0508702648168118ae8ffe0222021e810ec282f43c0a13040a1409965c060266909680b4f45eb03cad16cc0634431f141650d483aec21810511451b811e90b408c5747ff021d810f433b31417a13041254050a1d14ae0301334897704bd012d0169e8bd6026d018d1178e506944ff031fc0f1885b842965060823d2315d1ffc0a2e463f016e1137c052c03c623ea9117c047851a701ad169d0246e0af03ede0a9206b806c381b181bec505104c302f384c7411e90a228ffe021e021e82020b3150f030511431621948194e31ee0c842f3a7f0004d604330ec644e0afdbe080084794288a315d156e4fbb44f5813d013cc500c2806a1024113e04500228823f811fe0e8b03a5039dd1d34bbb80733a39a909ac08661a3b0fd211a3c8d1f4348232b80cb0065a033c033e819ec0d3712da14048a028851202848d4404dfc315d6e1c13aa18ae8a26028a013a96a2226fe09ad40261d968eeb42eb3d74a7e4810019fe08866042f8216c1eb407c203e301f101f1e8816600b88e040cac865946570196819f40d170697819a41a6e27e012da3fe3a7f388d951eb407c203e301f101e1c8f8f59d641db823ca315d9fb63bc327e5b3f69160e0fbf03f2011f008fc47df0f134e650f7d04005d188ef0c9f96b3e11ec2225fd09808f1a43cb212d809580816432b232b9f48c1f3099e23e7e08f2848203cc01e900f5008fb079ba3ce90f08878e5ddb8219875f63e1075e5051167d3a135009b01dca18bc87724080085a067d62252c094c0ece4765a2199e0147f243f961dc611ae2fe12023d3e7517760746076f83d281ede07e007ef03e697f083e2a080085a067c3a252c094c0e5e03b083b5c1d9c8ecb443301359e01419d119d48cae032c019780cd135ee08f28a26028506738227411e518aeced44241027b813de04f8027c839ac0f30079903d201ea011ee08fb062d8317c1e6e8f3a44330e04514544f4a42fb02fbc9ed8b85d9e03047a4288a3d5d62f2b86945d701bc50de48de646f3a1bd10d420d4603520352c1a9c0d4f06b381b501b9406e906ed81c301ab606b206bd836d81b9e06ec070f01ae00e1406e4035349f39c2e93c009e020f5758bca261c9e368cae0330833680cdc06780340034ac9e5e4f360260214f910ee052a9def2705468fa196019d40877277fa11092b6414d01e7ecf2a45d5821de785c144509808956043b93c2d16cc095a043b0cca90f0886a402808361c0d8c34f922270400432b034381a360d1e138293b009e1c8d07465d019c410ee3ad49dff053e452b8d1ee77fc10011ffe08164657a19710cb00cba034701a440b20e1660bacf35a08893bce080088164657a19710cb00cba034889c15c344295812bc845a030489bf8200221dc0a944edc465701a009dcc853402a602059195e86580675099a8200214f94e0a8d1f4348a196019740cea032e095b040b43478200ca705029a014f91a0e8cba0338bad482d02315d9d5c85a402ef02ef80c640e8b031701f310f888866026b010019d6a4ebf4657019586766054e429a1811832f0cc5d093c27e04334219600d1c33b307ff8164054f434391a1e8cae032c019780cd027e0662f4a22461f935009c6e4c009d513b1985d5047a4288a11289ccebbb8073fa1324944e88d7273f8246d164c0a1a2748a1a900d5c06be21cda24e9186e044961818ec0da23410051a8e06a806b50365c0d9c06d006e381ba0682408ef5a2c8105913b6884e04db22b7971822aea0c588d6e46b7a1ae50d420d4606a58353c0d540d6706c50367c0d88345904c3021e80e64ce6a25aaa13c10c932e820a228a2f050db3a7a72bb39910bad28ea9cbc87e403e52219809ac33937a0704d6272d8219a678c11100bac0866139ec04f91b2a3d680f8407c619d10135810f4043c19d99344d113440171192328f5768206564657a19650a140cae032c019680cf80cfa069d033a81a5c06690673034dc098225b49b0d048e27182175846ca8f5a03e1039dd9d14100108f2851166df21024113e04500228811480e72074a073bb387d140e073244d58219a65b414459bb0052265f50135810cc4c9e073fa77290c58cdf2435201af01b0e06c606ff81c281c3644e0463da2cbc0bcc4c9302fca19190c044c98039f2307c0c1c4dfd023c223b911ad2d9e0b428d67435a21a841a8c06f106bf816c912cc0bdb04c3133e8200a351c1ad40d97036701b9808f088ee44258446011ae04164735220d808304a830733ad1d87e908d1e465701a0071dc073e5a7722b59e0ec10050da88daa46d5a1a841a8c06a40350036581aee0d9b06b502198993c04784477239fd109608d7020b226dc0830041a024a2271c16353272080284794288b35049af8236547ad01f080f8c4d144216135f809ac2324600b81959195e86594657019600cb4067c067d034bc1a74066c0675034b80cd20ce6069b824194fc025b40443821e809824d872666214890d420dab46d721a800d480d4e06b501bc008f088ef59b9a22dc0a100416423507918507016817018373644cd22d3d09680bd619ddb7428288a281d2164219a6bcc9f8186cc1f71f5cc11e50a228c57651d133c59ae08a0702810135a683d35b90fc930a60b408c574316213587d72a72d19f08e8c417f40bfb02ff01f7171dc33b10260225fd7d228fab585a22558195c0b1a045d032fd0cf4065a034c03119144e4b6a1f14823b91e348d67435a235a90d420d46035201c201b360dde027322ced183ecd4a148d2ffa08f485d102fb02fbc980289070247132cc9a628a46039c81ed01ef40f5e5fbf8f5ba697b332873bc14450b42ca3a268c210b010cc087a077b221d8140e052246d5236ad1a8c06a406bf8362c1ad404c8423c22ddc116e045c12cd4d1011b2a1f080f8c04d6200b89cb467c2c77a08f28511462bb28e809ac4cf16681a281c0a044b3945838fae567c32cda0a228522436a236a91b568dae4350835180d480d4e035001c381aee0d7f06c58366c1ad406f099e107ca986d047a42d0b3391092408b702480117016768b1e259ca132116ee259a0802847942d0a315d08f088ee4425810590830041a024a21320165e3b65458d0326d0b94338742dd0139896728b071216ae8c5c77411e99988144608008479444f8114408a4086699810d67036a011e10922148a993c0511426b039fd996c052246d5a1a901ad44beb11dd051145038140a577c100108f285114507028bc9922889f0229039dd97d40866073fb2fac993c08ee46b3a1ad10d420d461db2835de64cc22e808b8073e4733a303a64c421d824a42b9871dc852a0340a7a9c2b0c22dc10f6125208f285a0462ba3ffc94744c3a11b2a9cd80f8407c6026b1005c94c0842c042f88c910cac8caf432ca32d9195c0658032d032dc0cc20cfa03450345c1a5e066c0334834dc0d1227e00483296d0145c8887043b021e81dec87c142ae1315908c408d70497a1e45163e3aff431a22bad13fc0640063f81164188c856246159a0b8288a168511de8d67435a235a90d420d460352036181b8c0dce06bb8362c1c3404c844c722ddc130cb387450f042b10b940b961db2819190ae0ca8b09294c28661302198986a07ce98053f8442d02315d17f40bfb02ff0cec409ac30b443ee2197937cb2daa09acf40e94744c2243f201f2909ac08667a07062c660221f3909ac08661d1889cb467c238ee04bfa13011f568956058d022e811dc8d67435a235a97c5206a106a301a901e34870806cd8377809cc8b3b460fb4bb84330fe1009aceb3e97f88a46039c81ed01ef51a8a0c58cb634647031a897d0cbea073fa164897d64a2765d0230dc1936870e43508353c1aced16611af289e0a228a1b944f0511462bb28e809ac4ba542160219810b6232451b2a1f080f8c06564657a1965802e0cae032c0196819f40d2f069d033a80cd20ce6069b89f800c68a5b425e1a283814360a2e43c8a27fc096804c16e6d047a65d621f050b240469048da35b91ade86a106a30359c0dd20ddb070f011e10a920b3b464da1639184e08be062321810787411e911de8d674350835b81236892a505f4ba211b2a1f0a02852e690fc928a20b2408d7061b8326d09e0a6fd1c3f40171d188e3b894e685a042d0a315d67c23b7644bfa130117f40bfb02ff03ead0fb8895619d8816486e24be91465fa32b80cb40656033d01a60188c8a271f1483c69117c4b6a04772359d0d6886a106a3036580e1c30bf06cd8326d186e05ca04db8ce1d0b74272e08c408d7027507968200a1128082ca82a10d74ade2588128e896b28866023d32d681236cb554859092a947b4b4d11b2a1f0809ad01420a22862c46b721ae90d420d4e036a0385d98a411e90a22862c426b12cc012368d6e435d21a841a9c06d4070b8148918f6b3db428202818163c4b3903e54a73a5998cf847f0884c043c12255c78d411e50fc8047e962f092a258cb2cb10fc8f40e7462191e1fc22e3b812fe84c043ee23ead08d20b261f48b0e6d195c06a4032b035a811dc88be1f148f1a83e501f39e58c11e570ba3f84423e03bed0f12bd0270810400423ca227c08a20452073ba219808f4862c426b12bb595e40c7b438421c250e148e174350835180d480d4e06b38356c1af60d47035d0d1341236c98624c3893a8288a1410140c07325c610e67823d214450c588522436a236b90d420d4e06b701c200de0091b463db2a80930c2cee08008479423d214450b42862c4507028bc9486091b46b7235bd0d7086b9435d21a841a8c06a406a5835381a9e0d6706cd037281bb6070103860356c0d900d9f06d30373c0dd80d4706cb8371c0d880e171a26831ed0c7c4a81444f811481cee8866255002ced0c8c8b2e42dd0ce1d0b944aa302882235c8b0e88ee427109b68288a1430136f2a620b12058c039f2e3b90a540ae60340a7a9c2b041685165e064642dd0ce1d0b940b9705cb013490984ca8a0477215c10ac82aea08028ad6046b0105995060612422f4a7f84af822ec4e3d28e894bf29f608f08836159f04d6253c21f900f94bd030f8540171d189298171dc4a7203e73acf82d02315d67c242ea44bfa130117f40bfb07d5acec439363712432321979183e0cae078d21959f14d01411b2c315d085808ef423c21188115604d6043308c9146ca87c203e3032bd0cb28cb6600b819600cb40cb7067b034dc19de0634652281e4511ae1f06185441223ed10511449502868944e4a3a25192219810b607c2505f040042d02291c0a480f660202010187ba63d6a09ac4a2d03e101e45323ce78a18aeca29431805fd83e7517a17a061f2a080084794228011447e9639de08008479423d21445930a8409044f8114008a2073903a5039dd1d34c9d942fb02fbc70d28bae0378a1bc91bcc8de7437a21a841a8c06a406a5835381a9e0d67036a037280dd20ddb03860356c0d640d7b06db0373c0dd80e1e035c01c280dc806a60ee52d13493dc091b640b121a459dc100508f4851143162241c140e052262f9a2cbc19340c7b4597219190c4c0c16055d1163511ac0416445b821ecc4fc11e90a22862c64e02241c9398467a6337a31a80c94062a58592281cee541445141c0a2f0433014453b94c9c2450d839a91355266e8c728b2f8a4705116491b26dd141c0a1a0735226a8096808669335051164c311d100a4489fa026b021983b94850102820399d9318c65b435201ab80d7c499643822383d0d420d4e035001ad8689a093a4234039a9141e04b41d01a13a14e0a9c4219ed062a462b2309c0c3006020735226fd141e04ea4df286788316231ed0e1086a11a02a11a473fc2c9873fc100108f485a0646722918148e0524052503d980808040607ad21eb90f7cc91f24909248d12544961458f012681654049c218d823bd085804d6022202a6d1a1c8d0f4657019600cbc066813f0044e823d214450c58c744026b02198929c8a2f028701264143e43cf61db82ced190c0c5659c821c190d4920ea0a22862c4291324e0873686a40383018a918ac8c270643831ed0e1086a11a02a118808d00f1f4507812d0861a04446a7504794316231a88cb686a40222037781bfe0b3b42c4810f0120c90064334232b80cb00685068782a590a9c8bc670c5478a23a24862823d2241e48f417459e3c100508f485114316323dd165e48fc2337a31a80c94062a43822383d616486a106a70281c092205020358836581b3c06b603bca11e111dc89b60785a135810cc084b09722255c67c2d3320a22862c4517832688a46771a08f4851142d0a18b10a92467a626d028bc88ec864c050f0286c192c0f1f4315226a80e08870543832383d0d420d460352035380d620d86036d037181b9c0d8b037d037781bfe06b60433012d08be68986059da17e567c31bda08028479423d2144518ae862c422511f35160e07b403f2011f008fc07ca43e123f39903648864483922688cf4c4da0517911d9143c0c96031521c110e0a870647072383d0d420d4603520352c1a9c0d8606c5837780d5206b604c302ced3b92892602490262908f088ee420d0212c435c144570d28bae0378a1bc91bcc8de74350835180d480d4b06b381b501bb606b206db0373c0dc81dc962f99deb823d2144590ca85f61c34a1bc50de48de646f3a1bd10d420d4603520352c1a9c0d6706e501ba41bb60d5b06bd838780d7006e40353077251676b44d048db0ff1145e050e050fc83aa3a21218910cd215e08f4851143162246d8e4e06b8435d214890d480d4e19edc77a8200211e90a22844a026b0772590648a2f02870286809320a1f0793221dc907486a40354035a8682408ef4435a20f8102c9006432e232b8197434684348a70583162355c1b0e06c603850261818f685e65c0704014288a11280a4485042410b1a848cb686a4035701af89038093a4224a2128688cb4ba8703062c463da1c210d42340542348faf859792014902c478a45930faf823d2e1a50bb206f146f32379d0d4206a406a5835781ace06d406d7837280d70070a037246b9823d214450c58890723eda174417de38694378a1bc91bcc8de74350835180d480d4b026b021981a9e0d67036a01c301b3e06ec038501b303b928a0702912326818f68b2e432321898182e078944db1161c70ba0f265e810ebedd79414450c58c7d22337a31a80c94062a58592281cee4c14450c588a2f064d1148cee4c100508f4851142d02315d0a92044a2351a2fe817f605fe07bd01f190f9c8fe7637891e21165e4792448391e848cdec53445179148c0d48078246ab81af01bb4070a026b02198165cc790229d91e9408f08494420c087e8455811701e34895709c105114316231a80c94062a5859227e8140e050203c123c6909ac086604ab91e404df51e29164c1f720cf08679465701960199e0cbe860d047a6334891b823d214450c58c720239911d100a44c778048dacf6c0d7086ba4352035388cb60e1718f7062c63b610e6d0d480706062b2321c18f6870843508d01508d21f72080285a143162152418d4465b435201ab80d7c0dd606ef0387c1676858e63a322fa80bd80649031521c110e0a8e0f4350835181a9c06a00378837a80d6c05b25a2681830127488cf020b2ec39106c041a0b810c9b461787dc8316215240da88daa46d5a36b90d420d460352035380e1006ea038301bc00c548c56459dad2ae17c41445141c4727450d01e5909ac0866025a013a50cf4c30a19ed047a43163192d12368c6a035c21a9232dc11e90a2285a1431621524120e467a626d028bc88ec864c050f032581436062a43cb226a80e08870543832383d0d420d460352035380d620d86036d037181b9c0d8b037d037781bfe06b60433012d08be68986059da17e53a68097b42d402498179e89561315047a4288a17440bec0bef1c34a1764175c06f14379237991bce86f44350835180d480d4b06a70135810cc0d5e06b381b501b5e0dca03748376c0e180d5b0359035ec1b6c0dcf070f01ae00e1406e403530cf847462344d235e02ced8d8489070493917cc291411e90a22891b449510ff114345fda08f48b2f235c10fb048dc1445091c272d235901489140e7f26080085114316228bc19340c7b432323058182e0fab478d214a80a7c84c0429a3472826b469aa1cb0f5e8316231a817bc465b43520d34569e8d10e08f485114316215248bbc0f7f47af03e7d7632462d2329119348cf2467a048da35b90d7086ba435081a901a9c06d403748376c0e080e17029122ced0c548c565a558321c2c7512ee31cc11e90a22862c63348246d8cde8c6a0325018a98bbec2ca863645580315231598ac4456b88870d6e46b7a1ae10d7486a106a301a901a9c07040376037981c2e062a59a8444382d0a18b11bcc07060315231590c920c2e1a0885b28288a28bc8c70463c2325a21984e0b17a208f4862c448da35b90d7086ba435081a901a9c0ddb0382114d01c2e0b3b59958c56823d2241c8c6244da88ed0511450d81e4910cc2705025a074d04bfc18b1165e0c9a2291a35c823d214450c5885d102fb02fbc70d285d905d701bc50de48de646f3a1bd110cc06a106a301a901a960d4e06a7835781ace06d406d7837280dd20ddb03860356c0d640d7b06cf836981b6c0dcf0376038780d70070a036601b900d4c344d22f3a28bc8bd0091b62f9a2cbc19340c7b4597219190c4c0c1704db1161e292411e90a22862c459db138109240b1a064b0286c15742eb267bf092a7963047a4288a14898bc0091b61f610ff059dc1445140e8d7208f485116215911858b0a85f605f7910b50de286f246f32379d0de886a106a301a901a960d4e06a78359c1aec0d8a036a0376c0e180d5b036101b201b3e0da606e781bb01b0e070a036601b900d4c439622da0148909220a078aeb05114517811e90a22b44d22d282ced89c0849204930287808f0898602160263a29b410050c588b2f064d031ed165c8646619e23058182e0bae031302ae8136c45871aa1b163511ac041644bb022dc09a48494443d84c28200a112811deb41202b822138435c235c68b2277e89c28b2f219e211e90a22862c62b9a31a80c94062a4707ac2c91a9c0491050381ad808f0842c8a6d454f218d915600c548c5662b582cb9872d158a0a22862c46eba1bb10d420d46036a01c2485d6148a08f48511456d023b909220522436a21a840de2070866a10511431621c110e0c86a1035201c201b5633c818f704014288a28bc872c4523229a21a901bb40dde038502cb98a6c842c229d823bd08f0b349446b022dc66241c121ace86b64350835380de2d34a675833e1864d05a14316237980e0c062a462b314b10c8514120c588c7b4384a35181b4c06ec0597230d80992d50e0b42862c6286031ed616407084384a1c290c548c564350835180d480d8a037f036980dd80b2e5995230d817960b7e199a354382d0a179889fc86a406f301c180c548c5643050cca80b648b2e42e60d4106ebc369c1bb40dfa06ff8386c165c85f943232305c0c1444e9031521c11660606a11aa1b0c141b2c0d9e046b826d84efc11e90c320ada05f3a267c69c0330e424808eea1cb44dd8316237780e14cd168678c4da2264447682d0a18b116360b3b46eda37791bbe86a103520352c0de207060380018a918ac864203050a2302fcc11e90c58c4bb464b112540c5487064707a1a901a9c0dde035b0cf2c59dc11e90a22c4a6059da376d1bbc86f0435081a901a9c06b1037881c201ad4070606d7018a966a00522430c012459efc11e90a2284920493814890da88dab435081a900d6206f10384035a80e0c062a59a8018619efc100508f485114316228bc192c0a1e031521c110e0a87064707a1a841a8c06a406a701a801b0c0d8b06ef01ad8130c0b3b4249011e10858084b19d60cf84082c9f48864d047a4288a18b118f687084384a1a841a8c0d67036a0376c0e080da6059da18a90924092704772148913b404c90a21047a43162152412368d6e46b7a1ae10d7486a106a301a901a9c0d5e06b381ba41bb60704035901bb01bcc0e172216911048678862a462b2d2ac66a04443217c0b3b831621928597410050c58840e020883df90c548c56621921928165c8c7b456d03058182e046111dd062c459da321818f6962b680b43961c34c33c823d224a8120e43dc42fb02fbc8678847a4288a16850bb20bae21cb016c90de286f246f32379d0de886a106a301a901a960d4e0355035781ace0d8a036a036bc1b9406e906ed8356c1af60e1e06c381c280dc806a61a2690fb01676c3fc4517812640a1d0ef60802862c42a490e6d12748c6a064da233c08d2058e4313010591576045e023c220d82b4c11e90a22862c459782c981654049c024d02aec18f6852244772d048190e0a0617f80461823d30cf1872c43d6424e0126a19fc11e90a22c3a74517812640a1c43cd185fa1a85a02c18b1876e0b3b46430191018ac87044382a383d0d420d4606a7036181aac0d8b035b026185c0608ef42160ceb0323d0c9a1bb686ee46ef21a841a8c06a403840357c1ad4070604772d0480c548c565a558305c230c14450c58c399463510e6d0d480706062b23218190e0b3b4b4c852286ef0444859dd0d9d0858439586e33f841eb7040142a490d65119e4381438221c150e0c8e0f4350835180d480d4e035001ba81bbc06b6020b22ced345411e20b42862c42a4818a918ac8c2e03248d0440b6486f143508359c0dd20ddb023c2cff459dc18b10a920c7b618d81c2108f086a103748376c0e08cffe6758191e21932261c867a435942340fe100f228444025a0283c6a7ac3004fc105a1431621524867e3405435081a801ab40d7a037881c2012748c7b5a26a1ad11ad486b646a301a901a9c06ea06ef0383c1676862a61878c56859782caa19dce7607adcfe107c7c18b10894431b0477a23b96824042c19d606478864cc32a063da1c210d420d4f0435a20f9417c14458648050402f330aa843d0e76077b414450c588c87060b0305c0a44846146d5235186afc14450c588d6746b521ad90d4206a406a701c201b560e0f19e70c7b82c7230b939c428984fc0b32d13af0cae032c019780cd027e06e2505a145cd8be78200a233c085024ea0cd0866a432c032dc19d40ce702608590da87c32182c743ff809480e5f076303b281db40770077321dd01d9e8ab71fc2076686438c7b93733eb98200afe6085c0882b03b883ba81d9e87664557a32187ff10b5d0ec4076403b603b7c0ee48ee720e80ecb8288a16850c588ffe2117216c00bf80bfe05ff818000c020c76063b83a580f5207bc07e501fb80b540b5a063581fc91f3c8f8e455781358802e42372154a10b020b4b3e1035021a841b340704031481fd1470240810260221e81e368956078321404272411e984940b3e459fa1624852c07f44314a1c111c1c8e0f43508352c1a9c06a0036f01ad811de926008f1051151c087ad40802851142a4909350d4806b806d58375884e80f1b613c860052fd005225fb7216390a0206b4445f035181afe0d9b06e58272d0ad2841e0965047a4288a28bc093810153475047a6040a216c464886564657a1965196c8cae032c01968196e0cfa0697834e8198e066c067b019a41a6e0cef13f0096d084a00f2e53ada359d0d420d9e2129a12700888046623af047a4c00a12684ef4315d81c240dc0c69047a48602126887fc1bb91bbcc1675d9c835180d4805d105db8eb9c0db00d6a06dd843010fe88f2e423c222ac825841221e3704794288a315d13d604f404f301fd11e36c0fb1e5d0ffe2112a2abc6a068f9a07af03e581e7641d01f37047a4288a18b11ffc0fff02a490769123404f6027d027d80e6c079a079b01e881e9607a607a7a1ea8090c0488063783ced0f3884d6200b907ac83de8a3b04f5813d013cc41e048a181eb11e3ca324459f22cfd47020656432ca67c1195c065a03520345c1a5e0d3706eb096d00b1cbaff42af0aeb8288a61fd0d480dab83c905114216041690d4086a1036a107800a4484d804d788d091af4144513d604f403d623c2947030206835e41b36064106e08380403f20e803d681e6e07c480ef05116022b06f91476105a48a18351d0d4c8b3e459fa1a901a9c1b4103850fe690de8423e17760f4a81ab05116022a28ec0a3004f404f341b683cc81ee20d3c450c167cc1b0167f0ffe07a703f6a0d3cfff0316414450c588ffe039c81d080e8c074860668e7787ff103540fe207ba07bb03f181f8e0fdb07cda3e2d820e415307f33062d20b486a046a3a1a990d4206a406a70376c0e08070a037a02cf9167e9e1470034187059f22cfd82b9060e1bb6c167435081bc4f0a411e90c58c175463502ca83a1241604350835b80de2091b4f0a01248703e11e208f4862c463da2c6c82d69e1446f3248ed0d48049a37d1047a5c00ae07c827ce25e08028dde485fa1a901b7610c0442b054686b381b7011de90da08f1070843852385d0d4206a406a70359c1a8e06ba46a3047a431621358802e2381209c21a900d700dde038502cf9167ec0504216104f418f6c13b458d81a8412368d67024d08ef87ff016487dbc3ff876ca8b261f6f0ffe06a3835a80db20dbb08602416808f088ab209601e318244ec5e080285a142a48ec55117608be042b02a290a8c8b760a650c576040a8c910cac8caf432ca32d9195c0658032d032dc0cf00cfa0697833d80cd20d37067789f804b6840e1031a2181013fc0c4644dfa2738517411e50a228c5747ff027ac09e809e607f321e311e5684d6200b88e048102a324432b232bd0cb28cb64657019600cb40cb7067d034bc1a740cf60334834dc19de27e012da103840c6889fe206e228b9162cccba0b408c2a1baa2311912dcd48e0b40860404ff031190c828c2b05e38b4f8288a18b1819040ab452303d9c1ede0f5a6022a28ec0a3004f404f33fd58288a18b11ef40fcb07ef01f19808a8a3b028c013d013cc1143059f22cfd36821b4d435201ae01b0e06c60364837681bec0dfa03850fe692ff08baf02ed3fc38200a14450b42c0774293029380f680f6a03dc83d791eb684d6200b9020061aa407f47bf213d013cc238103c321e418102842c119222a290cac8caf432ca36ed195c0658032d01a901a74069e069b83778167c8b3f458f01624d044cf86025cf0fc288cc35480ba8f7e435208e041b760a8a42164050a01f0144509ac39c5201f90114707e87c2200b9011c80ba86a4203403e3d7bdeefd247024050421608c9110b60caf432ca19600cb40cea0673405b823d2f064316435a811de8444043d0a0bd0982050a04cb21f05096808d70f2333e11e95097f9b94add05127c9cb6224a99e21396a24f998bc144509b090b20a22987f43521010109b0e0e666a2e03a74c43e1a0a228a3b028c028d813d604f404f309f7c09ac40334cd10f868316300c17faa1f0a802e4021200983e7d1e5ebfda5192232bd0cb28658032d033a819cc0a0f025a3a2982e888e041f1e9143059f22cfd36821b4d435201c29fcd41a4567588cba032e2324a0088ff68faec18b108582324432b219650cb88cae032d032e819f40d170697819a41a6e069113f0096d07fc69143059f22cfd36821b4d435201ae01b0e06c60364837681bec0dfa03850fe69175e05da0847a1bc50de486a106a3035781ace0d7e036e01ac81b6cfed608f28c5747ff83c390f22baff4575a30380878dc4667c211cc19d603c3975e41e4622860b3e459fa6d04369a86a4035c0361c0d8c06c906ed037d81bf4070a1fcd22ebc0bb4108f4378a1bc90de886a106a3035381abc0d6706bf01b700d640db60353041687f66098636d90401423d218b167043fa7048da2cb909240c97023b211b9085445460802847a43162241c1654049a063da11d90b180461440b820ec0a782a2a0c58b0c621370a7a02ac0fe307efa858203a101db00f420f6703f083f2c7f083e5a09ec073603b101e680f440f4b03d503ced09ac3b19138282199e26c175809ac08667d733f6c42fe03a581dce07a903de03f280fdc0f9e426b02198718c27051f5c8fafda57411e9120ed152080085a05e090f7847bbcbf5e44a5812981cbc0761076b83b3909ac08667abd0400423ca14451ffc3ec442048227c08a00451047f023fc1cbe0739074581d210e940e7a5fa0227981cd484d604333a0382d02ebc9169e866e44b7030ac195c067a13ad04d604330fcf17e7239fe0a228e9a5df1bdef8288aef8c7e248d36469ba32b80cb4068003480e3b80e7cb19346eda1bb91bbc8ddf4350835180d480d4b0350035681adc0d7a06c3036580de2070806c58366c1c340d6a03800d13471820e675c610d1d87db21cca4b683f08039f2e3b90d008d064657032dc1a3c0699676d319346eda1bb91bbc8ddf4350835180d480d4b0350035681adc0d7a06c3036580de2070806c58366c1c340d6a03800d13471820e675c6101cc968ec3ed9468f2347d0d208cae032c019680cbc067806750339809820c574222011390a28394b44dfa2f59a88416810b428b4f42e0816c916ee05b902dd017e97d9a0986043b04c6823d214450c58b35605ef0246d18f69c9b050386468200216817d108a4702923dd7824f09f810cd086581c34214d1417cec6474623e914657032ec199e0d0e069b09f804b683712465fa19810cb40cb7034c019f808f2843c04832221c6a0a85a0462ba14d00a7c8a5605a7afa480c68be970623231fc0a1428ba08f285a042e202e3870e22a7e0bd2cd760cbc3317424f09f810cd08658068781a3868f6a0be08f28511462ba3ff809ac08661f28a2c1c0b0a0c67076d01ed01f7e0fc643f2011f008fc07ca5f3903f3913d638db7bdf05115c2e8f4080980897f5f33a347979e28cae04f30d1a0793414457cc0bcf7427a032b80f128656224b04c044bfaf3dd195c0656186e244946e52051603c4a3c9979be8ae607d7ae2c83e8c14450b408c5747ff0f89517f40bfb031881dd01ef407f143e72e8c467c23e2807f3ae3b8676204c044bfa3ead6e24865e4657019580fb8b19346eda1bb91bbc86a106a301a900d400d6e06cb0366c1ad43e291c618f1a9e8784008288a27ac724ef7be0a228ffe1f0c03ce81d9e0f5e07cda1f3076323acf07cfaf78c13d6f7be1ffc3e03476301e640f480f4e5c2e8f359f03c10010cdc86714657032e80cac0d0e068d8341de9ac14451eaeb17944f5bdf09d8c8cf8476ec840042d02315d0bbc0bbe1e998cc5d127c27e05396819a10cb00d0f043b820594e2ef4ae09b0047a431621764175c3869488603799167c8b3f435201ae00e14f0520a2284d8789f051147ff0e7147edc10010b40bdd2452381490169c073803cc03d980808040619e387ae8288af5a913d604f404f30f5d010cc0400423caf71108a00451073521359d01c1358080085a0462baf6bd17f40bfb0318018c40f9c8fe743cb23c69676233e1198ba130112fe865e4256012d8cd6411e518aebd8b4583816141f7e047c023f01f291f9c878947932e17475f634685d79232b819bc86714663019e81a1c30dc432c032e8144c05140331019e41a0e38ee1a38a25680c0c0877022d04e19ec383ce80f983acf1f3f3d8443d20f40c7abc168118aeb3ac19f08130112febb7642ef02ef81e548f175e99812d809583317483727e0820021681094c0e5e03b083b5c1d9c84d604330cf844bfc10010b40a74e026b021987aba894b0253039780ec20ed707672cf844bf43ff878983d5403f881d201e9c0fc607ed0f4287cdc10010b408c575e2b8e03977e806a406a3835a81b2e06ce03680f2bc7a523d0e42ef02ef80c640c6603e62e8c47a663317424f024f84fc0a72d0334219601a1e068e043b8d1ec40b410010cbc8cae032b0343810ee08164221014d02a7425a9a62c10010b408c5745fd02fec0c60063103e723f9d67623a3119f08e3b8662e897f426023ead0cbc8cae032b01f7162bc86a106b70e3041e3484ac32213d0807cfa3d5c1f9c33e119d63b769e8183ce80f943ac50df3bcb19c2ebcd68337219c5195c0cba06870c3711a0e0877044b840190a68d2360b4086800342862210b44096f70b30400468f21a4576328cae065d01a0068d0065c1c7703c9910ee07d147d7a235c102cb193441f274682d02d2111a0c8cb7034c8312d18948b6e05c70b4f823ca315d08883b410bbe26f9c127c05160513021dc720c3cbb427c8317c71e405a044bfa13014b80a49c425a025ac195e8b6e032c031191a5c185a7962b90c4337219c5195c0cba032b019c80ce80d074d9f33ac0c8f3b768200211e508f484500228823f811fe0e8b03a5039e91d34887a02220e80c1cd4bc6702272f1f5195c066e03400130171dc073e5e41a347d0d208658032d033a819cc04c11ca5a17a017ec900c437f21630163406a10a978246d617e04684ec9249c44ad0399d1cfe88be046b88ee8288a315d0c588672033a034d80982394b42f402f5817ec900c431a21bf90e00863e03508352c0e100ddf063dae05059f41979197eb15446570196815cc0d1e066f839fd0e7ca49c42602235c12b408ee445f0e678288a13603b9431790ee48ceb03f961fc9043d03bdd67c2edda0802851142d0a3ff80a4c0a4e029401ce40f3207b407bb21038787c84d860bf380e435201ac01ad406e6037401c1878660f7e5d188e3b9e11c11e90c58862a462b2ee6477440b3e459faef55190c0907024d04e8111dc89c602b3046183d82f0740f64847a59a20947d8af42c6811742b3e18f685ec0b6506b806ef01c28167c8b3f58fd2127192dc10010ba23c011e06210201354efc2080085a0426b0219877e0894b025301d841dae0ece59f0897b8288a3ff8148c0eca07b781ee977f089eb02eb07be8288a17580f7ca04a1c0721a901bcc070677670ffe1dd40ef0c77ce07f103a403d381f8c0fda774705115df121d18778284d83b953bdd45dd83d280fc00fde774705115de0a13603f9631790ee48ec643f929c1608f4862c42a48e25c39363b65529ea31590c5486a106a3032180dd206ec02c722cb909240ada11dd051144f5bbbb93a70e0390d480de603830eecc77703bb742eb0fdf99c88e9a82eb03f9c1f9c0f57774705a1462b218a977323ba2059f22cfd70028708435081bf9447c1ce40f3207b403dc03de876329c160c588ddb46efa1a841a9607080380031ed0c842fde0c58864a032482cf920102fda080285a147ff02a5c76ae8a4605270293c0a50073903b201e641e6c07b407b501ee00f720f7647bd03dec08220ab61dba0e0c009ac3b0f11148f5b9d8c821983a6804005d6a34c384d50ec400a228f5b51d4aed9d135e0bee0e9821650167c85545c468ddb9db08679c59f411e90c588d6e0384104a86eda1a841ab406e106e701ec90894334419b60223ce3ec16850c588ffe1d95217f017fc0bff030003a581dce07a903de03f280fdc07f2455b0ecc41f1c8fba42c888325715e2cfa1a5e86994657032dc0cac0d1e033808c918ef4376d1bbc86a1035201a801ad40dbb082d1d1d826b0ecb876201fd20a2289eb0314a685838343ff8757407f103a401dc81dcc0f4e07a781ee81f8c0fc707ed03f6c75fc8aae11b2a1359d87c1a45675cceb21e568ffe75d9040146a3835a8082c88bb08f10866759f0866719b04014306031590e088e0f4350835380d4006b671670ffe043d078186b3a6238278429fd14d458ee6e5a312a411c108c082bbae88200234790d228cae065d019b80cb8097f5a3984c082d0225fd0980896e220905910537207b846b8fb78200211390840dd3a1354eb7a08f48ddb46ef21a840d480d6e06b50246d08d023be1ffc3abe1d6903f9975a60f8b42ac074d0675834cb5382a63b8f0a389a87ff0eb3c75963e2e0ab005d60e9a0ceb1c76ce26920b481fa195c065a0337019652e041979197e8cae032d019581a3c0cdf63bd0ffe02160219840fe3e2e080284794288a1685156c3a674252012a009520e5f076303b1c1d940eda076d81dc00ee20774040d810404e9c9bbe051d8146013d604f404f3013580eec8ebe43b02e9a40eccb4ad5d3a0283c09683a8742160226c46489caf432b2196512540cae032d033e80cd20d371b8509069d3f025fd3a6e05d111c0a2fd91a3e869042f436b183372337d195c065a0667834d819f6384412da0dc2533042f7c343e04d146c7a1b210d420d4606ed82cf9167e8b274a7b0558043339cd826b0e92d0ab004c974c30498111f3a5b0a2305115ce281445707eba4e1a67a9c0533448dde451d99e3837f237fd0d4206a4035001bc41b76105a08479e1a8288a6e3914768ca6080085a05d13a2198744a8a47029201ce00f30079a07b303d9c1ede108c0ddf0e8c40a22853e42e8817580f7c89eb12b4298e0167c85910f630479434021a09195c065a0667832fc37ce5fa610f4089627e7222907c539258200211e50a2285a05ce3a28ec13d604f404f309f7c724a8a7a1d050e7fd129604a604a701d841dae345f475fa25ed4e7a892b0497019b937ca13a2080084794228011441d34b39107352283c096804e84a7d097f823ca315d73d28c6707df81f9008f8047e07e723c99672634684657021dc10f40672033a04019098204b60507811044cb4e78518ae8c6607efa3ca93a6805d6025a097f82d02315d73b28bfa05fd818c41fce85d6724d39d4719b270504bfad2d012d4e68208f288f707aba1e11675419e2043bb90599d6074d04dc6270504bfa12d0797c14457386a7df426c1d15820021681724ab9ba44a5812981cbc0761076b9d6a9c698e6950ba205d61cd8a1d081d34908c0ddf39378288ae6ac72488fcb07f3a6ef9c94414450fc20fdf4ddf0accd09b07f2e18aeb99f4319031981d16e32e69881002080084794288a16810b428c5743162e4d911fc08ff03a101d28100c108c0ddf021d810f40732426c01324729205b245b302f2c4e0630b842fd23a6916ee05e802f70e5ac169ea49c44b5819b90ce08cae065b819c80ce80d36034c813044b68099759db028580e7c8634525fa18f8ee2c34791a3e86904657019600cb4065e066d019b819f40d2f0675033981a6e097f4260213044b68095e5ca58113909940a2e44fd026ec09908c4b46c5a2b981a8c073e437724bf85130225c4cd416850a920bda02fd22fd933cc05e605cb07d9d3c588b2702ca01a844b080d6702a402aad688c74c270d2e1b60a2285a0462bae49117f40bfb0318018c41f96108c0ddf0e4981fceb8691599a1360fe4ccec5362488a5c1fc11e518aeb8e342eb021dc087826fc1c82a319c08fc39061c86219b90ce28cae065d019580ce4067408032341c088226cf4513044e84bfa13014b80896b0c442cc6032b4e40c2004100171f88d1e4348a32b81974066e032e064404bfc6f9c71f2191e71db0479462ba27bc09f23811444b8e3b50cdc8cae033a095b080342b99375c25fd4b80896a04b581959195e8cae032c01a0019fe9bbe0a22b8da42c103f3921181bbe1c348accd09b077260a22887a1c66a1e841eae8eef426c31f1827b01cd80f440f4b03d50e1f5675827051a87a74d131dc3ff80e928ab61cf70e9603d483f299d6413d1c60c27edc56c100508f48511445f023b908f088d6046b811a4082c89b7048da10680a04271e37e611e2632688be046bb8ae99820ddb8efa08ee84ab97f287ff03f19156c1f2a1ffc0748455b0e7a82bc0faf83e122bfc757438ed15fe1c4a700e8578057f8756994d347f872da15e873fc15e073fc1445128e105746f107044382a1c190d420d460352035b84a7a0dde13a80b3f835086e184630906865f232fd0cb0065a03310332dbab41f79bfc4100111cc8472441782059107e084670c3071a1107079c91070d2c11f14076607ad83e38707ce0fe0af8222311dc3870824b0424910b0e1a5211c9c1453fc95a14c700b3e42c88e7f937405a187ff81a040d189d2e0a22893b049fb83782f405f9823ca315d160e05851537065e4657034784e0acb1a080085a0538282d3d14ce053e452b82059200c8caf4657019600cdc0d0f04bfa2e2c54d414450a3ce03e63b439ea0802b84208f50ec6076d27e084530229c4774255c26041e71c18c144512760a3f04a38c2983aa426bc92fc1cb9c1a41cb913d6381f11dd0e261a678eaa83d6382187c33813873b03cd861883dfa0a22854902912acc81b5486d6459fa35181a9606ea03800a4d02c743e3d1d36e01a1ace8d6a435b21a840d480d4e0384037781c1e0b3f5c008b3e850d97e1838f01cf1c02411e50904cbea147eb2e208f48dde63ed044404b5b7ea8288a1478147ea52666841d521f3e8e5a63b534cf1eff06a4035c27508316218a918ac864a665705a155990accd568a85a853b10ffe07ff81fa40fd48fd7072503a281dbc0f4703db03ef9bebc2bd83ecc14456e8c18b20bd4266e08f48fff07c3a8dbc4e6687044707a1a841a9c06a006b701ad820b435460477a11e108d0045c123725bd0264821e80a228fff077f213606f8237cd043bb7cc84b3b7be823ca25fd0cdc8cae032b0333c0ce406740824213040882d6960ba2372751c0b4a48288a16811ffe37891ba22dced2efa096a04b5812d0155c055807cba2d3d1f0e8b660847a2edc6ebe06f146f321fb1130c06a10352036280dfc070a1bcf284790be805046b5905a04316217e90bcc0c7b4647021dc209086564657a1965195c0658032d019b81a5e0d2e069b813014b680b6e6e8505114316215240ca20ca6063da1c250e148e1646a301a901a9606e20376037b81bcc06e002a4011e90b4085a147ff85df412d604b41b9da3e5d169e879445570156016cc0f8742d928478211e28f54537817410aa8861c049b859686c32361d0d8886a103520352c0dfc0de6070b20c7845b08df82ba25bc86150142409d28c464517226e826cc11e512fe866e4c8f29cf5195c08f6043ba82583288329863dc3ffc6e4e3bfa0c2c311a662eb3e1032f21301195c06566e531d341a5a0d68d2ef826fc3ebb04446a6527e04667a19a5195c065a0337019640d20dcb26a32312e12feb4b404b5104882002445c2d0414451ffe36685b8603e1d0ab033ac1b89a1278127e27e04c8f01d610cd284f404f5819681e2c87ec432ca42a9382ab6e8557b3178483231190a100c2a0cce0a2e9b55096f5b84496d009fc28ba6e0037051b65097f87ff874d1155e0f97541cb6e48200214451ffe096a04b5812d06664879444f38279809e407ec43ac23c594702060604ad013010cdc8cde4657019600cac0676033c8205909b408ae09c104795b65025fd0cdc8cae032b0333c0ce4067402608d6900800840142a482659132e887f0220817a0102c8bf6441701bf9082c86a1029c27e68288a3ffc470207ec44f5827a813ce0758478b21e51141e36bc04bda10f1330410010b408b6a025602d3d0b840b861b5602059195e8659432c0196819d40ce602608997823201104940c10010a228fff05570156867580f9759f08da3c662e865e465701958197636855b4aa67881e2c84f203ca212d8c08c14451ffe07ec44f381e51096c7eca0a228fff049f024fc4e5a0758427a027ac1e2ca42a0fd9051142d023ffc12fe897b51c082da80fd88b4f44f5827a813ce366b03ac23c590f2884ac175f9048829c01118555c3ffc0ae40afb11b7a3e99470296f20b408b8705c7897f87ff813246cae0f9745578111046b0849e051309f810cd0866a432c032dc19d40ce70260b5ad8200a11e90a2285a1431623ffc0a920a971add227e8145e0a070280814101e2cb6174557015606bc00f8745fb284d8507206fe46ff21a841a8c0d6e0360836181b2c0d9e06df01b840de20e06038401c381b160dea048da2618136c0548063da2cac0aac8c9b42aa2834c111604980537016c9082c8bcb025802978098c85c0420c0786909740c4e3ac50401423d216810b42862c47ff815243a6833ac1aed03e1d0ab42136141c8d78017ec86fe46ff21a841a8c0d6e06c3036f80dc206f1038401c381b160dea048da26180a900c7b4595815591936a0d30445816c9082c8b6605e5820b809600a5e05a7ad689098c85c0425c810603c348c4e04bfa8e043f6418b10bdc211e463da2f2c6a661c226bae9b121236892a2fd3040042d021278144c27e04667a19a10cd2866a4657019600cb40cb7033c01a0019d40cee0673813046b5608971417a265909700847025c813680a7cb16f666535a1136221278144c27e04334219a90cb00cb706750339c0982089712b6282f843b098e82d02295c14ac35a245a7a1105954c26590a145fa608789aae6970412208f485a1431623ffc155c055807c3a84d85072358342f70d4d917960bf7437f237f90d420d4606c301c201aac0d8b070d0261818f6898b5701a263916fc09260c8d040142d0a18b10a920bf6437f237f90e0086a106a30352c1b0c0dbe03708375c0de206f603840362c0db006d604c3015206ac085e605e5831ed0b64a0d34325029bc51ea85d04595810a0e90c100508f4851142d0a18b10a922ec244c5a2639120e041c048f810590a4485380f9da155115568c9a02cb2212815de0a8b45bf8532822208d5d98bc11e90a2284a06a7f047a431621270193414420944246e0ab43e1e08883537662f0cae6a13044e44eba6f9432f44fd832f4168517b431dd423d16e017ef047942d02315d132c84cc428901428142c05ea0483218d1169ea5c605e383018320c18185a7ccce9422ed47e14dc1f660b428bf645fba2f2c17b616ca66789c060b408c574615030ac0c688c06169f0eab4577075686150181031a421dda7bc2bb83ee43a690af239fe1f9c85791f5f05a0465d834784e8e10923ea810022dc017e6155e05581eff0400432f232fd195c065a032b0332c4e90205a661c8b2669cb0400440b21359a5c418b10e140e1f1a708c7b959185b285e585b28288a281c16340494459da745c6bbc2c681a8c0d7709290511470f8cda1143c0c2f4e43062c46b3a35a90d6c86a10352035380de2070806ef037fc67e60e0f19a833ef8707b35099f9b3689a56873c910b06160411cc74a12ce25ee1ffc072803a403d380f740fc6697d34bc080134b8102d34b81a5a081682d0acca90b50cf2a080089aa1a5c1811864d0c7b8707a353835b41959195c065e0df3a82f82d0225fd0980896b2edb0ffe1a568f8b99633317854b88d950aac18b1182c2cc867950ffe07ff88dd40fd4851147ff832ac0ca81fb21ffe349c03f622be87d743ffc0afc05801f4d0cae065b832e81a3c0d36068301a684dcc0b4f52da029f90b8c312a625214fa19968cce432d032e8197e069a198ba28ac623cc4a1664a29fa08008a7f58da32cc823ca12080ea2893f65f50442029a33bd8218821983aa410c4753425680c0c144809c104b60256081682d025fc1169e8b8a02e202e2c153689d7422108ca8200219b80d0a097f4260221dc096c096e0e6098888200210281c4e0eeb59c901358c20c1005089408ef5a0901098435c11e90a920b3e459fa12680b1c88be11dd0401423d21128688c0448420b21261a09410051094084f11df047a42250241c0930093704450cff0686c86a106a78359c11deb41210d704014288a16850a9206a006e301bc40e1c0416455d8326d682486b446b5235180d480dcb037501be81b560dde06ff81489167685f942c721178683085bc05bd056982d0a15240b648bcf45cf01310ba9ccea4200c16850a9205bc0306017e51bfc870046a30352c0dd40ddf02c70b3b82a48359c0dd20ddb0382023b916768c5642b3058e8200a363d0d9086a106a30359c0d4408ef578b88ee86c381b241b560dff67a90c7b462b216850c58860a064301908167685f9459722f6c0dd885b246a306f28c8f2221d39ec100511dc84784425846e823d214450c588c8b028282ced21c2246e0a228bde050f0cf310bf297e20a450c564643852299da8511824908ee82d0a3799471414142914135810cc053e434021a09195c065a0667832fc4fc0c3620a7c854a66b70c574603018180c6885003fe90ae64b790bde050f09a682210221d417c14584fc0a78e188d0cba032e33a5843b810f138a4175879bc23bd083223ba5c068bea671d04004217010c040b41f180f882381426b034790d2086914657019681974065e0334819704fc02324662f05d60f8505d61d9705d61cef087a03bca82f8316235b90d7486a106a701bf81c2ecdd20b4285b245dd21bc50d4237be08f4862c455b8423d228630e5059f22cfd1bcc8592059301a901236870a376b269b0bf3047a4477a11e108c404920497a2c7859dc164417be0ab60cf33310823d214450c5886b806ef01c2816768c7b458d844490a1c246e110e0b1f153f0c5747ff82a6d0a9c8c8f0b2105114287011a4164c24ea0b2431ee156ec9a20b42862c4315231590c320c2f179305b28316218a915b40c2f0dda8b3b823482c9856f415e83e0cccf80f828aee0f810af702bc07d087c3215e03ec418b11bfe070a05fb22fdd17bc9a6e131684ce0bf305a047ff81fa01fac2d3e0a10241a0cd0865819ed0c8618f705a146f301c180b6486190c55053465a9057c057f01da50a541d9a1ffe28400fd90fff07b503ef91f0c8fcf455ba89e86570685986ca21dd390424a9895414890a0831ee0d4206a0082d0bdf055b05548288a1b181b560dff0856217980a08098e42fca133829141a846e7416850e088706435081a900de20dff02d922f6c2fcc11e50a228c5747ff03ffc09ec09ee04f7813e009f20719073701d841d8c079803cc81e841e8c87a407a503d390f5007a9047b823ec18b60c5f06558c7b40ea28947194ea2ab8156c0ab7079d23cdd09accb2e08008d1e4348a32b819740680032e029fd14ae205a61c2318559628c6d84dcc5df610ee9bf20b408fff029a01108089c865e43302c551195c0cb7065d833180cf40d0e068d834780cfc05901373028b9153e853e431002958169e8b8b0212213a4465c12e44cb41681654431b613828c5d9624829fa0a680442053f211393ea69c16632e3202594ca15e879fc144564f48518051b0279809e8078e43c22135833c4328c079ba17599434674023988f3a433722abc195cc372080085581890a21dc64748ae61908a32b80cf41006441f810802744135808f4b26b193a03cdd63f061fe0ab0087a0777ac8b41e74a223110b0c2e13f1e99860ba23268192d0f37823d218b130fe91430847a48ed0d480b3f459f212680d70070a0c00a3268825416850ab0087a0777ac8b41e74a223110b021d810ee26fc0227221fc64748ae6079fa1e790b2224bf52be068811bb686ee42fa017240d420d460832236181b160b7704c304c699190c6d863721006453fa32b814ac066e493904004c078108014fc97f512ff30e119140c4a1628e8534636d0ae6079fa1e7963268ddb4377237790de086a106a301a901a9c06a006cb0366c1ad40dae190581e1133c430dc443b832b80cc20678067d01168145c8621137f04014288a1404117c08ee423c244851096095f082d051147aba27ac0b0031f1079d22abc09acc61622248b2a30031143035202cfd167c909b424e02ca88894885856462b3342ec9064846f0c6581e748ab618e8a15601e6eb1af63b506644333232b8196e0656068f019c0470297020bcc05b24c3f0bf78288a888c444e221618e9228fc4ea09c95418f10574d55319718d703d5d614c31c7142008858564610645381b17982b90888c444e2216082b8ac8c4d5490644573817640f3ca42345fb217b91dc41a01195c0877200d1eff080105e4152d0400466581a0808e4884614fd30e61e6f04d618d503cdd61cc883a080085a045750175810ee26fc022721104102c9006432e232b81974066e034001a440980a49c45b78a7f98bd051185578c5ed09acc63e167c8b3f459301648e4dcc61563168cae032f2751986e21981196e067e051721888bbec3ff81ffe281c46570c3710cc08cb7033f034fc0ca028ba6234c5e209b0087a1ddf3161043bb173826b09c1461c229fe62c4b16d46570135940e42da80b6826fa08008674080321108084409aa132d0ddf5653044311a960700598f312008e5312002392c558473418b11bb606fe059f22cfd17ec8c9705931c9b98a2213718a741979197e8cae032d034780d04c4a208880877045b219890cb00cbe04d5044e826b0175861c229fa080085a043c2222b862468cae033c0c485088408164657a19710cb00cba0663833d80d22313118970b4f8303025684df421e82f2423391856096e09d31a7422190a071237054a153705a05373029f914fe8a672c7710064221013590654199119968cae032d032fc09acc37209acc44a0cc886664657032dc1a3c0d0613730a7f988221979197e8cae032d019d019960400423922399115e10064221010884cb410010b40844e443b821e808841006440b232b8195e865c4332033680cdc0d2f032c032e8198e069102392239950388458046728e040980897f44af2273c16dc18920af03cfe0d70a86e435203798847c1a010d048cae032d032fc089c887702211006942884798227210f0110e401a0c588f5b539b02edc0a8886dc46dda1a840d48070806ef037fc21368b3e459fa2fdd16546746155c0aaf02ac03d6d176e8ea608f485114316235b80e10091b450f8c7b855b088585fbc2419118e237e089c88774fe10511431621c110e0c86a1035201c201b56448e18ac86464382a351870d410050a2285a1428d014700a3c04a104a30c179148c0a4e0527838dc1c740739073b01d901e6c0f6a03dc03de8081c0b5613a8235b91ade86b9435d21a841a8c0d4b06a701aa81afc0d8a037f01c100dc406c4070b8a0fc0c58b06c42e88135810f4077a58392179860e08c7b42c907b29701a13244c3417d017de05540bbe8f5e8316231590c54b05f58322179818f68c2f0f65062c42fca192418f68c175f05087a0ef5047942d0a315d0a92302042c102c18160e058402c2839181d0c07a213a8235b90d7086b9435081a901a960daf037f0371c1bcc06e002a403fad60508afe02be02cdc0b30059a03e122ae80fa287f847f7a15601fdc852a03ff01fd91ff60ffa03fe03fdc1fec07fa03fc83fa90a6085d905bd0bf78ee4ac08d175c2cb842ccadeb82d0a16c90bb2bf620802847a42d0ab661155c0ab6059b81664156e0b3617f3a2fbc0bb20bae02d921bc50de48de64350835180d4806aa06c5036bc1b940db606e781ae06002886f021c9a91823d218b15fd62f2557be8bfb15efe2750458781c880e84076c07b38bd540fa4aff043132eb38200a15240ad0a5bf159d0f865bdb047a4316213f05c0673fa5cc82e7957602261c5fa22fd417eb8bf6c5fb08718039b01d89788c10d80e220e2a5f8d2fcc0b43072203a101db17e3422780e2007305f8d05a1438e01ce80f340f6713a821ae10d480de602d922f2d7994100508f485a143162bc445f4a886f021c812305a062faf02d921bc51bcc86a10352036280e08070a04c7218a90bcc2e8918f7062c45e5817e5131c8d8a46c5a1a841a8c07080382af29823d216850c58af7b02d921bc50de48de64350835180d480d5e06d7837280e0806b206db0373c0d700c5643152bc955efa2f7f13a822c3c0802854917aa81f4918362f24440b814c4117e2b3e0a92044a021f2a6c8200abc5823d439b80f429d4217962f7557b9a39b80f422f324ea10f9617992f25823d218b15e948b0f07e58bda10c040c1a030601e295d9e1f4a0b4285490225031590e0887054350835180db40dce06ab0362c1b962f5503e922b3916fe0a5f021f04c885738a1690fb08462175922b79186c0a764793a20f8118ea0be0c58af3213a823a5c5e6e0c56438221c150e0c86a106a301a901b0c0708070d0bb091bfe0646179089868301030680c1807345767af1f8316235b90d7486a106a701bf80e080e1702fca31590c54864903050c7b87cb286f853b01f61186cbc760bf28bde18f707d2073f2750823d218b14ea0846c058782b783ec4106420b4229c1154081f053b02b783a0411e90b42862c427b013f00e340f4b03d503ced5db205b24378a1a840e080c5643152180809ac2edc079f2306c1e14aef9421e272d9611810010b408c57478f21110141e044e432f232f9195c06580339019d01a3c0d36033c813041334899645eb017a80970063445a7a205913fc04ae045704e18573811105060113a17962ec246a301c1418ac8602060d018301e148f3e45738116011cc8664466521999195c0658065b819580d100d1606832ebd86ab0362d701c73f975e4110808c810925d76100243e4baba15ce052a175aa15700a6827940ac30ae702950a7b83ec210050adc8adf442b0a768200a11e95d4a062a438221a841adc0dce0d482e2f82d0aba7c0b648de6435201ae173dc18b15d1086a106b701c205d1c0c564382a1c191a8c06a4070d037fc5d208bca5d19062c43232e6583162182836140c7b53a8230bc390416850c5886fe0382031590b78060a02fca192418f68e1746a701ae836141a904ea105a1431621e701f0c2ded46b721ae10d7486a10352035380dfc070406f30385c18ac862a42d9216f00c142d040bf305a142e0816a05c581cfe172e86a41724411e90b42862c42a482c3c18dc2d99031521c110e0a87064350835180d480dce037d037fc179e07d842fca2e682b7416850c58ae3642e6030b80c32074013a8235b90d7486a106a701bf80e080e1702fca31590c8431ee0802847a431521c110d420d6e06e709d41114e08aa5b872dbd16fea13d80e30071a039b039bc0ec4079a03ce23d2c0f540f3b570ea18643d0410050c548704435081a805c280416441f026a8fd9410010b40882e04d501110089c865e465fa32b80cb40656068f01a08102c8b4f429a029596cd410050a92044a04c72262d083810fa0802847a56eea21bc08722dee031521c110e0a86a106a301c200e1c0d8b16e1098e830c8720839e01c793a8416851adc8d6f435d21a841a8c0d4e037f01c101c3c0e1703152b7080b9817e60b42862c56e621a840dfc0704031521730185c061902fca179818f68e1746a701ae80e809d420802847a46b7037384ea088a704550b70d0c321d0215be1d020c588bea02f3031ed185c326e080285a043910391c0e840e8703b601e841ece07e107e583e191f2cad99031521c110d4206a004d501110089c865e465fa32b80cb40656068f01a08169e8a560fda21001105c0816429a09c1429f418643ec4100508f485a15535a29e80ab02b2115ed0b1f05a44843916ab8b5b50b502cbe56c029c051bb68ddf43508352c1b0c0700142089868200a168508942cb85663a207c0dfc8dff435081a901ab40d8606c781c1808900986431522f6c173c269e080285a142a4811285952ac9a565309c0d1796270106ff237fd59708d460352020681aac0d8b0383010f809908b7e18ad0401423d216850c588549022501764175c05b2488601bc50de48de6538081a841a8c06a40355035f81b140d9a037f0356c0d8406c806cf81ae01b0e070a13a821309130c88a60453811501034081f021f011205a5205fa426422f7812cc8c7b460b89ca8316217d00bcc09a7463da25d90c307dae0802847a5675a10d810de048c0388838a80e380e4e072b838f958d41a9042d0a18b159f22d03138182fd917ee85b242f301bc51bcc86a1035201c100e14062a43248c7b82d0a1bf91bfc86a106a301bc41b1605b244c522dec4c7418b1598e86fe46ff237fd0d420d46035201c201b16070604c7218a90bccb3220b42acb342d402eb8597cacde5380a37791bbe86a406a581c180e00afda0802862c42a4811285970881a1663a1bf91bfc8dff4350835180d48070806ab0362c0e0c043e062b218a9131c864206170c7b82d0a18b117ec8bf742f6017300bcc062a54750c7b965ca18b10a920c6e0a9b27018d8509d411adc86a1037f01c1143a41685593a2ca942ec816c922180de6538081a900d70b27a5934aca61380ac9f82d0a37791bbe86a406a581c180e00ac9655e41b0a4ea12c8d164d2b0f56284100508f485a142d9244300de2a70103508abc80dfc27504453022a9509416850ba205d902d9244301bcca701035201ae04ea0889e038801cc00e740e8e074b8b1a473dc11e90c58891a027b027dc09f80718038d01cd81cde076203cd03d2c0f540c6f031c83ced58d085d1026b177d82d0aaff058ac0bf6437f237f91bfe86a106a301a900de20d8b0383016c918ac85bc05bf0262ce7f41685587086a1035001bc4589c16ca0a92044a588f040142a48112858808817043d01de14e068bcb06ff235181aac0d8b021f098e8200a105939fca70345e5812c01bfc9889131705a142a481aa81afc0d8a037c81bf80e080bf7462b218a90b7805b245e7a1bc91a8c06c2036401bf017ceac22461b07a08200a152408940f1e5607813414530887f040b810f8131484d604ab011394e7a065e4260232b81a3c9c160802854902250259c12ec881715ff210f81836098a426b03cf912ac0ae704bdaa169118e647a08028817371505a142d40afd10d4206fe038202fd90b9818aa0b42854906cf0375c57b68619031521c150e0c8d46035201be81bfe0bf645fba17a017360bcf42770261c13540444078f21139141e4326165cac4e0b428549159909c04574c85a805d702f68564686fe46ff237fd0d420d460352035b81b0c0dbe037081c201aac0d7f06c581c1818ac862a461701864173c05ce15d5015200f40040143162152408940c7b53a821908182e081a040f810f83a42a23344b3013202614100508f48438021d0aab8200a11e90b42862c55b5a17440bb205b24378a1bc91bcc86a106a301a901b1406e203850add809ac2b8a15beaae2110de04390593821e818f6a82b1c5d0436038822238200a11e956fa886f021c010e408740556443d017d0131c38ba4446889e0398039b80e740e8e074bab6e827b01c600e6c076203cd03d2c0f5404d6043b810f04df89aae0c58ab45427b01c600e6c076203cd03d2c0f540c6f15a6026a83a682b50435081c100c5487a0461b03c790968097f52dea7058200a14e815bc884f155505a14378816c94e0673fa0a920dfe5474035180dd4058e0dc6059c82d0a18b10a922b33437f237f91bfea8e80350835180d4806f1038401ba80e0c05b2462b218290864a3ec316416851bb68dde46efa1a840d480d4b037881c180e002b2302d92176418ac85bc17ef0bae05ed0bf682bc816600fb005a15589a1764175c05b246f321a900d700740039001e813a841e81580410050b428549022502f6817ec86fe4350835681b1e0dbe0370815200aac8554421482e7c09a2223e0b42aadf03a001c804ea08d6e557921a840dfc070405fb217b00b9824120c5105a14316235b91ade86b8543701a841a8c06a4037f01c100df80de605fb22fdd17ce85b242de01924314410050a92044a154e81c80559686fe4350835681adc06da06df01b844ea08548040f8aa7d14ee088f45ef85548200a11e90c588bf645ef817b8555e1f8f11e3031ed0e108709470ba1a841a8c0d4e038201b081b3e0e07035d018a1187ca750445381150103e04ba13b7040142a4811280de48de646a301a901ab60db6037101ae01b7e275042a40207c111e59b60db406e12cdb0401423d216850b500bda05fb21bf91bfc8dff4350835180d480d5a06b7036181b1e0dbe037081c200e1c0d5606bf8362c0e0c2a82421c010e82ab410050b42862c42a4811284ea08548040d0207c0aa88556421f01738173e088f464d818a109a28c7b460b813090c84096609910401423d2a0a0513c294945db8a8c9122e040c040f0a97d152ea52a0b42844a1529a16a053b00bf642e60a5c90c548e0e46a581aa44354168508942a43438221c191c1c86a103520352c0de20dff035481b780b648bf745bd203982d0a18b118ac862a551e02fd954162fde0b4286fe46ffaa3a00d4206a4036d01bc41b762a170b650401423d2168552948a9705578a711114c08a70455012281034081f14f88a8490dfc8dff547401a840d4806da0378836ec0e0c05b2462b218a90b7c060a02a22a589185e14f20b42862c45fb22fdd54100c564315216f00c840649423505a14316215240e088705438321a841a8c06a40378837dc0e100dcb0375037780b64a84605e5016f016f40be742b48325d43f416850b5029d805fb22fdd0bd80b9a02e6018a90e088705438321a841a8c06a406e70375c0de20708037d037780ae0284e059708a8c2ce416850c588549037f237f91bfe86a106a301a900e1006d806dd81c1818ac862a46170173818f68544460b0532823d216850c58a87d44fb813f018de063914c92a689535086fe46ffa1c010d4206a406a58375c1b76070606ef831590c5485ce030c81511165c0aca0b3905a145fb217a00b9829745474862a82d0a152451d00bf645fba17a052e886a10355035f81b1406dc037c81c1018ac85bc524d040142d0a152452c40bf645fba17a052e886a106c5036bc0db806f903820a2c518ac862a42de01730179e85b24fa681bc90a640d460547215111b6c084e056b853c86cf037dd4b5c1685173405cc02a3218a90dbc8d4b1c1d05a1426b0a58d173605cc027703c7908885cfe09922f9e0b428549037f237f91bfe87004350835180d480d4b06eb81bc40dd40dbb03830377c0b1c0c56431521671165c8619056b8849c2d94a3554a341e700e78071e50fb290814a0a2edc0f38073c50fb047a43162a44909f80e6f03ce231bc1e7c8f3b549a2a3a117b40a6f3e77054905fb22fdd17b42923435081aa81afc0d8a036e01be40e080c5643060306c179e9f4d3715040142d0a1a801b8c06f102d92296c0c180c564382a38391a8c0d4b06e581b78151ca4ad0a89040142250a1f51034081f039e239ed1cfca136108a28fc8200a11e9089409170206020780e3c8e3f471f284d842280bb7043528df85fbaa3cd3f1e86420378aa3a462b42f6814de2aae0b42862c45fb22fdd0bdc211e42de031ed18ac87084350870482d0a1bf91bfe86a1035201bc40e0c05b243060c5682d0a2a390a8c8a5b0537884d00b64a11e0ab806f1822528a08200a11e90894055e14652245c0818081e038f21c81514638fa0802847a431621524089428ab427e039bc0f388c6f03d023ced176e288b053701644516286a106ad036f80dc228ae42a4071f5109e223e0a9206e906eda87e86e30373815742b7a0802844a143ea2068103e073c473da1d01176e2136108a029b810d4151a0b428f865380a2edc1bb68dde46efa1a840d480d4b037881c180e000c56431522fd917ee85bc02e605b282a482f7c17ec99e104d3237f90e009f3b4553035181a9606ea06ef816382ce49d411adc86b8435081a900dfc070406f3095a40c588bf6462b218a90c92904a1cf69d421adc86b8435d21a840d480d4e037f037981c2e0bf654230bf786b721ae10d7486a10352035380dfc0de6070ba84e823ca135808e486644665a32b80cb40ccf065f8113908780887120d05a1431629c0c0b6497fe05fb22fdd0bd89a6e0b42862c45ef02f6c3f1631ee17b62fda09aca0ea1efc85790f6507f442bc8fba87ff28219411282883502351d0d4c86a10352035380dfc070a037a20c7821e27a18200211e510ee043c202905e6131d06a043508d4f941183e3d0af03eee08009f5108f30afe4e730558503f0fe642bc8fb7940ba3d5d0af23cfe1ffc0fff067d034f80ca0642e4fc827e3449f8a0490a549fb6501e8eeb42bc876a940623f7d0af21f6a0800847942d029fc9113e0450022901d281d34847042be0199119948666439f232b80cb00cb7068f034581a0c0561453fa29ed0b680b87169f043c13f7a7ed93f7040093d0a6ab9396a71893f503eb915dc3eee0af805790fa10fe742bc87dc86df01b853f0c10c81d7485790ead0548155726ea08f305a1431622d7816be0bbb02f0017880c780c7a03930393c0e8c0e8f076f83d281ede07e007ef016a40b5806360881a44300dfc8dfe438021a841a8c0d4b06b70362c0dd406d613a809d9d0ae4277113d2a9dad08008580057f82be80fe08f8a43ea210b808600816432b219650cb88cae032d032e81a5e0d370348a7908288a13584f268a2f4edb0400423ca1979197e8cae032d01958199e0ccb0483211c911cc88c6045788168288a14894f1a9dbe4dcc25b44b791be6199f047a4288a24fc4ed807d453c28246d140e745608f2847a42a4824a8120e058e02cf216501f348aaf0222011390cbc8cbf465701968199e0ccb04832115847341445146c9db60eb4857a1f6d08764ea90aee1f6d075a421903e290af03eda167e8b3e53a9a75c8200a9d6d11dc8419045f01059136c042613b7275708f5047a4477a11e108d0405612368926049382638e8ac2c987db42abc0888113a08f4a7370a230511474f2251cbebc14f914fc852a0aed08c608e50a6b169f040146eda37790d4206a40350035a8082c845e11dd0cdf4c8f21968093c7db20af21f060c1816ca09429c121ffe0f5b455b87b68316218a918ac8618030d08e291bcc11e50cac86594657019680cbc0669048321278110e113a1ffe23651f2f0bde193704004667a19a5195c065a032f01964089c8442102d047942210221c83e4100108f28d1e434821a45195c065a065d019780cd2065c048322059093c0440089d16d00b41094612370bcb02ec8bf7823d218b10b0c0b0e0b3906a40da10400432f232fd3be48cae032d029580cac0cdf0341014f9102c884712ff05a045a7a29580a6c14fa0a5429fe093c093e120d0bae02ec85b282d0217480ba82d3e08f2a6c4424f024f8144c09064667a19a10cd2866a4657019600cb40cb70340033a80cb2069006738225c080085a0443b821e8102c84c104cb212e4108e0b4f42ea180a821e011e54d56865e46570333c19ae0672033a034a8120c888602850100118ae8ffe043d07ec90982099644cd212e408440bd74647892f8fe3844e8288a9959147626a4484787e3cec343d681d960f3703e101f101c7607c6073b8135934d4179863dc14450b4085a15339a8c91086206564657a19650cb887544657019600cb40cba04f5813d013cc066e0675033980d220f8f478721e4547020a0f025a012f912ae095a026082d3d132e85c102f4016c917ec85b90bf5043c0288a96404b600f8f44f3827a80f228f0e4507812d04cc0097f4e9b817441dec9f8f05fba88705fb411e50cdc8cae0667819c80ce8090644430265910f413064bf2a65007ad01f100f8c26324c7d051142d0a18b1211e261451e32908d4c7004d8064302cf9164e0c7b438421a840df2260311519cfd87c7a98e84c70974a12d425fe0b4285ba2ffd0511431628f19484684d8064326018288a18b1187e2614076583cdc0f840e3b073b813584bda261d42e888e054936a3c64643013604c02261a4247259092de87d75087896aa0c588b3f459f292fc190c05943a25051142d0a18b1211e249b51e32321809b02601059f292fc164e0c7b438421a840e02061042de016f8ee4418b11bb686ee4350835180e1006fa11c00c7b92af03d681d960f3703e101f101c7607c6073b895a81f1ea5b34216010050a92043103aa297491bb68dde435081a901adc06da06df01b841ad405480477a11e14bae88b7020b223583e0c11e94ba2891b45ed0165122ac95f459f411e91bb68dde435081a901adc0d6a048da23bd0b28049834410479462ba2c58123c0634450b0a2e92d70400841d853191c0a10f12c84168118ae8c4b462521814180e0b4f430a063491178c57826b010f04b20238112d51f5d924e2130112fe895b32210400423ca144510ee087a022603bd909b02599465701958199e0672033a02059120c84c1468905a143370927116cc05b245ed02fd9172c257d3ecf0400423ca347d0d208691432c0196819740cea0334833980cb895ce0c588dbe437021a841a960ddb070b1aef82c887c18288a1685135e0bdf02fd22fd93ece85b905cb05b28483222180a140877043d020590982096a132d093f4093256842ec97fe9211a31590e0a870646a301a901bbc0b3e45938165129ec14450b42982a084784111085824d2128d02cfd167c85890593816440b28251e45ed02f7c0aa0055202d92151149aa052905bd0297817ee8a37026c094a018ac253707dda94ec3c4411e93a4c18b24650893f03e8215d0f56411e90c58a52f458d8124818f684e651d50708823d2246d1adc86a106af0366808c0139a0e0887054350835181adc06e10384037a81c34939e0d42883e0a228bf6426c021e877d4100508f4851142d0a18b10a92044a06eda1bb9478206a106a3035681adc06c106cb036781b7c06e1070301c200e1c0d9b06f5038680a9020c7428c828dc135e24e702fc292a11094088f424c010590b28041a020c87d9d09cc0a6e0537826d80b6484ba04ed82f280c3c0c9b18f70401423d216850c5885ee05ed02fac18f685b2524fa2c6c12368594126a817010a820a5e0f528aaa8200a16850834835a0a22862c525fa376d0ddc86a106a301c201c3420c7451b826bc09b024c042f702fac18f6a3b80c8d24bc0bf10b3f459f22c9d1dc410050b42854906eda1bb9494c86a106a3016301b8c0dcb037d02f3d3c588b7a0427029b8082c8abb020c85698555a29bcea54928d0b2824a13ecf10444fcf229b80a828ec20c5885f8432320c38e9b05a08200a14450b42862c422501808485223c6426a028fc0a320a37051d826bc09b00b3f46eda1bb91bbc86a106a301a900d620d96070301c201aee06fa035408e0018f6864202fc22f680b648c1e0307016f8136c24664c15041110a888538043522a9c14dc0418020c830e809281f41046da3a09217290b10800847942ac021b808f288661228a23e837ce887a03bc81e081d760eff0cf10f07823d21260119e04692cdb24450ee5021e80ef20ebb077d83bbc1e0e9d3402eb025fd12d47eca127c0516121fa1cc91d34a4330e7d242d423ca14a810f40efb077783c1d0bac09064573029fd2fe6333e12ae05d605730130124fa312e10f43bba10f41df210f43bda10f43c1e470244960a22a42542f708c1c5fb41445483418b20802851142d0a18b147ec23e844a7812a44810a4120beba2cfd14760ddb45fba1a840c84823208f485114316228fc0942094605fba246d0c84725a392831ee08f4851151f2214450c588ddb4377237790d420d46035201c201b160706063da315914760a36267f051142f702c9c17ec859c451d813600ddc8dde46a301a900df4070611c00c56823d2144547a423dd059fa147809420946062b2246d21d41c120a22862c46eda37790d4206a4038401c1818f68c56451d9f8f8288a16850c58a3c6451f82cfd1bb686a10384031ed0c84060a39f705a145fb22fdd3f1e05bc423d051146eda37790d4206a4038401c18418e8a3b18ad058c0288a18b139368c7b425081650eaa4438059f4376d0ddc86a106a3037181b9653060d42366a080285a14293029381c740f5b47b503d79444e151208f4851142d0a8858444605b251caa28fc094220c74e4a891b823d21445167e8ddb4d3a21a840a320d6e06bd0246d0b2824ea0b428708438521a840d48070406f303159183416ca224e16820b42862c42a4831a80bdc05f842de0bcf860b8c7b882d1e1a821888df87ff23718288a3ff819560caa1fcd072911070f9b87ff88da80eb08f8742c087ec91b3a2bfc15fc3aea0ea885801f1f0ffe11b083e2d156c3dfe1ffc0ab702ac8f9b91ae211111adc21e877bc21e8464e8431022721979195c0ccf0339019d009828d2208f490c0482d15dd86b721ae10d4206a406b38351c90a411e508781fb24483225a80a14265a0800847947ff01278127c093f0513024190cd086694335219600cb40cb706750196419ce232a03dd03e6d10f404440260864444cb4144509b0087a03bc0399824be3a7e0800885f042d88168200a14450b428ffe02520253c095004a9025501c501cbe0731076303b1c1d940eda076d81dc01dcc8774040d8104016ae0b5b0767a8c15147e0a3b2faf04794288a1358452085d1114a85f5d146c04c9022208bbd125422f4449f024fc144c087a459b04794bbea217c10b6043c4469047a431621524456686a10358835b80db40708048da1238456a0c7b443d01d7944848d8b4363235180d4806b406dd01bb80db20b3f459f21248163405920299014f045840a8a4216177d848323a790cd0866a44f301960196e076046750339c09684fce08f28511424f024fc120c8e9e4667a2798195c0760423706025085811da1636147a167f047a431621aa81b140ddb037c81bf8167e8b3e514e02628454022a302fd22f9d3a4e1bf20c58854903220bcf83162152418d40c972507047a42a481128124c10fa08940d5b0364222a8288a24ec128e0e9e4218977d823d2144544f0893b028d014780942094704a303a791236843106b7235bd0d420d46037f0356c0d900d9f037e02fd9445c174917cf047a4288a18b12fae8a360264888fd0d420d6e036d037dc0e10225105fb240311bfc8dff4380235180d480d4b036c036ec1bbe0b3e512c831ed16361869448da2c9829e411e90a9205920595014f012368544458d053283162152417ce8c6a064b82cf90ddc8ddf46a30352c1b1606fa038002fdd179e88761315050a133504b41337062c46ed81bf83ffe0b3e45fb2325c17ce8c7b437e23518384c752c84f42fd909a286fe43508d8f864f1c1b8288a11280a3404a1022404d0854b81359107411e90a2286dc5109208e823d2886c288c16850c5885f202f8a11a82f302f2d08f4379930b086a4025082518df4411e90a2286fe4ddf21a840942094606b7091b823d216850c588ffe10f8a1618161c0edb07b501f881f8e87e602ce2376d1bbe86a106a581bc40e00108f10fa02fdd17ec8bda02d922f2d0f94144509b0087a0efd047a4288a18b11ffc2155427b013e813ec09f7027e01c600e6c0e6f03b103b1c0f340f3603d101e981e9e87aa07ab0121809100c6f031c8875509b073fa432004014288a16850a92044a10cfa2f7c17b421a4449f810c43a6821a802d921bc50de486f44350835181a9c06aa06bf036280db806f9037f0367c0d4c0bf745e7a7d34082c843e0dc5214e01314854644ab0212c084c097b425a03c7909e4276e434a0bf74fd9a1a385e59cfe90b085118200a1bf91bfca1981bff040145fb27ced0dfc8dfe46ffa14e00d420d46035201a801b160dbb020b27d34e7f410050a9205d10847a2edc0bb40baf0378a1bc91bcc86f4488601a841a8c06a406a7036280db806f9037f0356c0d6406c203640367c0dc40e0706df81a980a90216445ef826990bf4844605e7a10593e9021670545277e0fa4c29b8154c0c3a42bf05114faea10c40ea4894738e10511422502cf90aac851e04a38223d11b404d14fb589768200a14451ffc20c2449d81470147e04a104a382518421284140415022780e200730073701ce81d0c0e8f03a4a3a5c0e98081a040f81cb942282136108b2174408627d760db8a1121b7705a14316229bc0b64910c0378a1a840dfc0bf645fba15480c88167238fa1d020b7c15120b42a11e05fb21bf90d4206f10f16229bc2d9416850c5885ee05ed031ed0b64870a43520de68225021a9086c353d0d5086a1035201bc40e100dff418f1fd60a8d0c7b42c702c9c2ce4100508f485a142a48112812368d6e46b7a1ae10d7486a106a301a901a9c0d4f0355036280db806fe06e78351c1bcc0e17107688395129e04a9040d9c718200a1685089405260527010380822086a15150ffe106881fc40fe4072803a401dc81e9c07ba07e303f6c1d6c84310feb87fa8f0d42dfc082c85380a890a6f02f8055482d0a18b1220620c745ff8180041923eea33c4113a0b220a6e0add062c484782fd93f1e05ee18f705a1431623ff8414085ae05af02d7c0bc005e1039301d181d1e0edf07a503dbc0fc00fdb47ef082a40bf0870046a58377c167c85911f6d051142e887d750862075a4264873d1147604d83a2d040142d0a822d148c05260527038dc0e720e7603b201e640f680f7a07bd882381514854442e8a08d8fd41d6982161f5d83840c7b831623ff83f148c6b102aa10b040ea074907730616020ae1fa80f0d23ff840ec1dd302d0a2a293ece8b7602e485b287ff1dd590328819840d820700fd410448200a11e9114c08a740af0d6a46b5a1a901a96102d036f0546903105118288a817c211e97d7451d810c4f354100508f486f14c2c21a84114c08a706b3811d808621cba0a228ffe0fc88811d0e740eca03dd26160377c108f0fc7a1360ee3415d008b0239a1ffc1fe20ff4880e11cbe0731076303b681dcc87740ddf07f5c17ee85e62517086a151d0401423d23ff83ff4889e073703a180e928e97040d0207c090805a143162152408941fd70a6007ffd0d4206c1037887e3d1bfc8dff4380235180d480d4b06ab0362c0db006a806b5036ec1bbe043e059fa2cf90c88058c1005a14c916fe04c836150511422501511151c8a6f02a902a983aa4886a428c0279834526e460c588ddb037f02cfd0c882fde1ffc1858082b86ef83f501fae3fe70a17145d0ffe0f0d27e3c20b4074807a703f181d6c893f0fdb840187ff012900e6007724c2c06ef8211e7e3e0a228a3b0beb87f711cbc0ed73adf051147ff07f550e9284d8361505d13ebb0a6e0e8105114c2c0415c3f501faf0f0d241683f7c84d80ee51fca843d0eff8ee49fc6843d0782843d0e9f843b9ea48200a21dc0878087a0ebfa20d80a888a6e1df5040147ff01d201e9c0fc6075b224fc3ba80544441b01059107c0400443b810f0f74c3ff80ba2108f03f881d201e9c0fc63ebb047a436e236ed0d4206a406b703778167e8b3e458d9ea68200a15241bb68dde435081a901b7c06e106dd8152015569e1a44251d308200221b823cc168517ec8bf745ed02f282d94100108f2886e02d0a18b11ffc1ea042d8817f017fc0bff0300018041d2c074c077381ea40f780fca03f7016a80c7007f24fa9217443d6c1f6045ef9f6d833304728d061f69865f844e8288a14304ef4684cfb3c136427541524167c8ddb4350836f80dc205480aa91f5d4218873d03ae410013a68097f425a025a833249be7432f232b80cac60463bd2197a34187cfa0cac0ccf040b21100483410053e900a8e420f020e84c5410050834041813150ddb037f02cf90aa42fda0d820d9e025d04ee8f9587cec3d6c2fda08028549037f237fd0d4206a40350036f80dc20dbb02a402aad0a8c85444425020d820b4100108f485a042a4817a017be1eb30e9a07ad83df686dc46dd236ed0dbc86a106a301a901a960d6e06c30362c0df40dde06ff83838130c0b3f459f22fdd189e059405e7a1fd11236953c04930262912ac097b4260225ac12d40baa05a7a1a4519740877032e08168200210050894054642a2220d83dc886a106a78376c167e9c2c03ae221a910ee043c049f820f8102c86564657019783d48113a08008401423ca11e90a2285490350035b81b3c06d206df01b84082c8548041f02128109604260555216501236848e0a9e07b090a3004f10797212d03a7409064334a21dc0cb40659102d051142a48277c0a201801429121a901b5c86d906a7014c90de0742a0a2284d8043d0f068288a10b00862054643ae2408d147673d2181c0458047322b19199486581a2d05941237084a082d0400423ca6f9c088240520802851147ff075843ad21dc20f34212901cbe0eca076d01dc01dcc8774040d810402fae8a3b0f3522378127e062c4225010c429f61e8102a322fd910d485ee0ee20d4f82e882edc0eec9e780227221dc08781be70220908a8288a1979197e99e20657019681d7c8656066f813c812fe8760443b812d884f43a79099273d20b429e13421607975211e0a8e42a3229bc3ab005b245bd05f882d0216851ffc054903f881d200e92077207a701ee81f8c0fda082b878690ba21e1407f3210c410b6085f075b242890cac8659432e232b80cb40cba0349034bc1a6e06910eea02a290a520b7602d9217040b920b4f4f12878b10d420d6703748376c3a3a04784aa70b3f8316215241b7c06e10384015203b7615520a228c5747ff013d013cc078c4795a25680c0c05b845e39a0f8200a1685151c8546429c029bc81d478202d0c3ff83ba407f103a401d241e9c07ba07e30415c3bde85d13c0d05d805db05b28efe21979197e8cae032d0195819be097f443b825a8851474d037ce097f425a19928200a107808342a2a0b722f3a1bbc86a41ad505a0432f2666cef543ff810ee043c0ee99de88503852285a7a32b868f410051ffc054642a224168106c0eb6420b224fc107c10a2432b21965195c065a032f019a4089c8886202105911f6f0ffe05370fb78288a423c3b0c84d8051d877183b921dba443d0732843d0efb82a2275602fc421e83bcc376d18f686a10e11062c4378a37990d4206a406ed81c28ead42c9c63dc100508f2851142d0a75bc10ee043c043d0761909b00a37073303bfc0f040eef0ebfa616030541044441b0106808320e9f42a2224fc14dc0a6f0816a75600b6486a402fc216f00d9c0dc7037301c1809cc0abb062b03bb90ad20f074cf101df10ae81be7022c0241911cc8ccf46570664831622fd917b405ee063da6a3d0d481c2a08008401423ca39981dde1057020b220f8102c8656432ca32b80cb4065e033486f9c483410010b40894b025301d843a6825ee0c5886dc46dda1a840d48070806ef1d5a84ed861e831621bf90e0086a106a581c201bbe0c7b45938b3e8316217b80aa40c7b459f243803844100508f4844a04530229c103408ee10d51012120d05a143162376d1bbe86a106a581b840de20708038001559211e05b24593817e1179431ee110c050a0ad51be784ab897b85a7a2e98cc4c337d323c865a065f9be7823d218b13a4286a106ed82cfd167c8b270e92235181ade07092095044a06ad81b88e8f411281ab406e104478aab823d211e111de8492086fa745059fc3518377473fd10f41e020ddc8d460db1047a42a48246d1adc86a103748376c0b1c2cfe16342cfe08f486a046a3a1a840d480d6706ed81ae008f09015167f182a443d077882d0a423c0b648bda0bf105a1452d815040b648bda155704004200a14450b4085a14e38220ac0948094f0254012a40e280e2b072f81cc41d8c0ec7076503b681db6077003b881dd01dd4081b020802d5c1d9e97d74c3e2279813d60a36027a01dd91d7c84b40e3d872bd085819e20df38647812f6897f44ad012b0174c19cd45a7a11040d228816465d065c83162152417ec909b42f701a9018f686d906dd81c210a6405444350815481bb62cfa08f4862c4e4382cfd167c859105938724c3942091b458d831ed0e109c9f0e130d6e46b7a1a841a8c0d6703591b8b823d218b11634058c048da31ed0d748d4e1c2f047a43162124812368d6e435d21a841a9c0d5e070b811850b1831ee0a92044a06eda1a841ab40dbe03708223c0a900ed642c8829b8555411e90a92044a048381650167c86ee46a3035581b16043e2e470401423d216850c5885490d7f86f910b600bfe0300018e818ec0c7703a6016a816b40c6b07cf270b0167e8ddb4377237790d420d46035201a800d620d6e06df01b841aee06d806e5836ec20b405480e20a165034180a8a45552126011161146441d8416832c0d1f8200a11e90a22891b487fa2798146c1c2d0e1902a2914dc0538023701059116e451a080285490299222dc10741252117415a208f485490df4a1a840d400d5a06b7036181b7c06e1082d026180a901c114483812483418706a193e18d234260401422502cf915548dde4447a1a90109e451a08f48549048da1650167c86ee46ef2377d1a8c06a406a5835581afe0d8b06e581ba80df40dbb03800163937e49bf7055522a2909300acb228d040142a0014e00ad2845e082d051142a482fdd151c90c445e7a14b8146c04f437150ddb342906b81237049e30210cae1a5f0cae0cf5040142d0a67bc3768852605270293c1e6c07b907af26f0433ce0511431622cf91bb686ee46ef21a841a8c06a406c301b840e100d8b06dd826180aa88c7b42a2217d010ec087a03bd214104c742c9c0bdc19e60aa9047a431621bf90e0086a106a5835b80e100ddf209d0b1b18f70401423d214450b42862c42a486e4518f40e8f02d4818d822068f9a4cf6a450c0dfc8dfe46ffa2798167e8b3e4350835180d48059102ca01a800d620d6e036c01ba81b761a31448da4168d0946e191cde0f3b48a182cf90b221e8208dc11da0a92044a021f025984c5418b1365c0e7b08a182cfd167c9b410da6a1a900d700d870363037d81bf4070a04c306d4d0bb40baf0847a1bc50de486a106a3035f80d641b6902fd2325c5f3c100508f485114316215240c880c7b45e7a3268165405920c00a246d13cc0a36027a01248124c098a48a822599102e11ba0c588bf645fba426d192e0644216305a146a3836ec1bcc105a084781519151c8bf645fba2e6816f416ca08f48511437f237fd0d4206a40350035b830fe905a04f3013d0366289070249045e88a8411e92338849a12370401423d214450c588549022506741114c08a7040d01210361286fe46ff237fd0e0086a106a301a901a960d860384035581b160d6a06ef82618087c08ee459fa2cf9146c0b27063da1910131c087a1ccd1b02435203798211e0bf642f702f68d47c3778167c85910e810401423d21048104e086f021c010e40874091702460393c0e58040c02428243c35dc38fa33a22cfe35041ab60d73217b817b41ad60d47a1a90d35c18b133cc0aab42ab229bc164e1ad605fb217e90bb4108f488603799167e86a40322185182d0a18b10dfc8dfe46ffa1c010d420d4603520352c1b2c06f103840357c1b360d6a06dd8377c211e05b2463da11e111de8b3f454725a9119160c8602c60118522300b7f09c905a1431626a7833cc0aab42ab229bc0a840b2705fb240b5201886fe46ff21a900d420d4606f301c201b1605b2463da2f2819166a460c5885ee05ed06a14351e86a40363037780e140b3f463da322c0c88098e043d0e2e82d0a36ec1bcc108f02d922fdd34e80b7a059f215482a241c011a960ddf34d5051142d0a2798146c04f40d34217b817b41a6b435203798211e05b24d35218b11bb68ddf43508352c0e100700063da2f285fbc3778167c85910e41062c4cf302aad0aac8a6f05938694434b886a406ef037fc0e14682a0b4286b006b5036ec1bcc117a023b2423c0b648461452d8a8e82d0a18b10a8405410806240b517ec86a4037f237f90d800de606f581a841a8c05b243840362c18f68644064302638096217020a2284f404e5236691b3686a106a301a800d6848520802847a42a48105908dc11464249011782c7410050a920d8f06df01b84134e85480555a215c4bb41524d0e415240b28088e059f2376d0d420dbe0370815202ab41a901bbc0b3e42c88fba858d0205c0a7047360c688c2a064f0c4685370fba82960b4f859fa67442fd4315d0c588dff0385067e80bf485e8064b831ed0c7c06344615032780a12192218ae862c45e30191018f68c8e031a2327c0c0809fe0c83117a23390e87076d99a282d0a18b116bc0c7a031b049c8881c16443d9418b10dc299da0dc506a430ff112f0b410d8f436421a841a8c06fe03790423c5fb41a841a8c0ddb037f01c24167e8b3e42fd22c9c0c8831ee20ae1858335517fa0cbd047942d026705093c093e04832333d0cd28cae032d060250d20449e0b4099b5022721979197e8cae032d019581a3c0cdf05a7a2ea8892c1001174c096e0ccd8648912fe844e433721100195c0656102d1143082d0423c167c904442ca036ed0d48426e08f4862c42c30391c1ed41143167f09fe0c690400432f232fd195c065a032b0337c102c896f12ff05a04c2086469168e05a20cb6866043310191e04b5897f8288a3ff81ffe0f4647a721d45128e60a20a228ffe07ff816081c8c0e86076d01e880f6807de43f003f191f940f2643e521f091d5c8cab055b8251cc214100108f28c5747ff024fc325c8b0602c2811f018b4194a0260219b919bc8cdf4338232b80cb0065a065b833f80d0c0694065f81998089c8877043d040190bc8083f054b211c911be8abe14b5040047ff021dc12d6097f43372337919be86704657019600cb40cb708032336c19fc0686034a032fc0ccc044e441f821e811be895e42f20116014b42a5a10ee04794c91223dc12d6097f43372337d195c065a0803232fcc24411e5323c097f44b7983b823ca19b9195c0ccf2fd304004c83a1979197e8cae032d0195819be097f443b825a840b414451ffe07e844a38759823ca315d13dc09ef145d0400423ca11e90a2285a0462ba3ff81ffe18504657019900cdc0cfa0342834681a5e0d3e0260225fd12ce188d0227221d810ee043c043d01080102c906e032ca19712020865a065d01a100d2218880265024192104107f027b027b81d8c079903d083d190f480f4a03d48316c18be0f37479d21e391dde8a2e465582d3d151e0ab7026c0194116cc05b605b78256816dc0a9643c221624162e84f20280862b90942094604a3814681236875146b7a15d01a8c047243122367c08c40c2709e1051142d0a60a10ae808e6423921891115604620613862491434189f08478625c2d9411e90de28de6435081a901aec06b8024a091b85ed029bc0ba08bf64b7006f68288a148909e086d443508d9e849f06189308e887730b30d461b17047942d02315d160c058507df82d3d0b6c0b6f152d11de218106fe435086f18200a14450b428fff0415812a409540e2b039883b790ee0081b05ad81d991d3c8760455b02bfc13cc56c6080285490806215190a88858c041b053282d023ff81fb410104334a19680d200b4f44ad825a8837414450c588de6484621a900ca40ca703850c7b832b0333c08008877021e02059202098470220844e823ca14451ffe093b049f983a84f3182b8200211e50ec20ed704038101420dc5fa63050090642c1039181d0c0eda03d101ed00fbc87e007e503c990f9487c24c0c8eae857f8415c2118604e0a228fff027b01c641cdc0ec603cc81e841e8c8f4a03d481d451e6e8f3a43c7232ac15fe0ab7082b8423013cc105a08479038843b88168443044e82002211c0842097f49c3044e852b053e823ca19780cdc044e44bfa24f810ee04b620f9047a435c05fa048dc1685176e0bae07ad85b28483232b8667c3de8211e1f1a2cca1e5a1a0e8cba0ce30cae0d0104c04a2384de82d0234781a4c0b4f44b7030ac14ce17220878241a08f4851146d5837780a448927167f04c40985047a4288a18b10c700b2a064b854bc12368bf6449397948200a16851ffc0fff041581290129e04a80254812a80e280e2b072f81cc41d8c0ec7076503b681db60ede43b801dc41dcc877407750206c08200b5705ad85bd41d3c893f0b88810c4bda41a906ef414452e6c128c023d214450c5884d60bb625e442a5e179c063da1c210e1286a106a301b500dfc06fc029122fd92a78091b4b9f159d823d214450c588b2a064b8246d17ec953c0380214891a961b5a0ba2047a4288a18b12efe0c7b43842385d0d420d4e036a0376c0d740522459fa249c123685942efd0b270767a2abc080085a04222011390cbc8cbf4657019680cac0d1e066f8130112fe896a04b5911584ad8b4f8288a18b1167c8ddb46efa1bc10d420d4b06a7035b81b3c07080380036b818f685224ba4a174408f48511443d01d79140e091b4495175285ef04d1823ca21dc087809064667a41b9195c096a0337097f831622fd90bd005ee032483b3d09dc0444055781d812b58113a08f4862c4595024dc18f684d04384a351836441445145e05190ab7011e90c589722464d031ed0e108e174350835381b140ddb035d02cfd1236892604c5128b831622cf91bb686ee46efa1bc10d420d4606a5835380e100d8b037d01c001b5c0c7b443b12898288a18b118d412e50b80a28bcb8544a28665c547808f4951c059f25ac012368d6e435083628a8cc1524089416a446a581ab01b1c16f8021f049d4945c14450a0a0b1b2d3705114316256c40ecc85580b32231a82dd885052a3d047a431625b3825ca14c00b6f82cf9167e96b003220246d21d62fde0d421bfa08f4851142250376d1bbc86f0435081a901a9c0d6e0354035a81b5c091b4b3a052285d382eac5a7c11e90ba216974b5ea1a841adc0d9e048da24a809340594024e05ac11d9e89db026a059943b0418b108940d4f06af0359c1b340ddb059fa322c190c058c027201184af8c11e9126e0594024e05a7c2d488d4b0365037ec0e0004d005f385fa8288a18b10dac0ddf0a5505228288a18b119140644029122cfd1b5c8d4e0de1047a42a481128167c8ddb4377237791bbe86f04350835180d480d4b06a7035b81b1e06da06df01b841bee0d5606c581aa01ad4070006d70246d0a90043e0495049d40ebc89ab0b36059cd0932591208941644423d2126008d2127b453b8aaa823d2112817dc086b0477a126008d0595a0888594608f495ee4b00a590826c20b3e46eda37790d4206a406b701aa01ad416521237076042ab0594508883b3e2504591608f28866025a025fd0cdc8cdf465701968199e0cbf0483224f82274112810d623be0970265a08f485114483858a50a320bee09b0963a852b0b4f822502cf91bb68dde435081a900d62070e0354035a80df00c9b443582ee911de8c2f030c046e823d211282c2486ee46ef2377d0de08d4603520352c1a9c0d8b037d01aa01ad4070006d705854251284902be3047a422501244af8c11e90a22862c459f22cfd193404920493814890da88dab435081a900d620d9e06b504b90477411e90c58844a063da1c211c2e86a106a70353c1ace0ddb035d02cf9167e95f04249021ac23c411e928e4246e08f4862c42250576c18f68708470ba1a841a9c0d4f06b38376c0d740b3e459fa21ac11de8478424d10158288a57052b9a8ddf43782352c1a9c070006d704a300a22862c45fb254f0ac0c11e90a22862c459f22cfd19340c97049384b940a448bf64a3d86d6823d214452b720b3e45950569d123684d82a5f047a4288a376d0d420d6e048da287c251855360a2294bb0a92855a82518566e09680a0f032f2266d195c19d208f4862c42a482ca8192e091b46b721a840df206fe2b39059417cf0bcf0bf1047a4288a18b12a5e156e084da246d0d480d6606b501b400db20db706dd856011bb68ddf437821a841a960d4e038401c001b5c0c7b45fb21930291411e90c588549059f22cfd163404920299023b90a8892e402b6031ed0a78870842a901a840dfc2fda08f4890709d004ecc59f411e90a22862c42a4828dc145e152f0a9e0246d2a9a0b3e459fa12681654059405930444918f686a40384235a81b6e0dbb0350823b90a7806e902a222b2c2c7418b108940ddb46efa1a841a960d5a06bd01c200e000c7b45fb22ca817bc05ee022484a0849d411e90a22854904938281c167e86ee46efa35181a9606fa038002f3c5fbc18b11adc86ba4350835381bb606fe070b82cf921202fda0a22862c4635053fc2a3e8a3729811516458d82cfd0ddc8d4606c584a2d0a2284d8267d047a43162152412368d6e46b7a1a841a8c0daf036e0376c0dfc1471437602cf9167e858c0322014c80bf0854442a9015b0597411e90a228907094614f885370ed6833d232b8337411e90a22862c4a60053ad0c880bf743802352c0dac0ddf02912127059f411e90a22862c42a482cfd20188ddb4377237791bbe86f04350835180d480d4b06a7036f80dc20dc606fb8357c1b360dcb06b501c001b5c054805fba14890c840499024e024d80a1c04e40477223bd17ce846145552150414dc0abb159d062c464583228167e900817ef047a431621744176e0776426b04dbc28688c6a031f0519d120e14770a54a1a841bb6147146458b3f8288a18b11b1e0d9e06e3037381bee0e060a45228bc19160a0606438276c167e8c3b0377237791a8c06a406af8372c1ad408ee4477a1185150c0542056722aed164c15c608f485114316251e8167c8b3f42ca024dc0938064402680148917ce06d642fd2352c38041bb91a8c0d8b267f051144d78146417dc139745930ed68316235781ace0d9a06ed823b9167e8c8602c601390230c4b9408f485114a22a2c78167c8ddb4377237790d420d460352035b81b160d6a048da23b911de85050455811701174042c099f03af90ed2875e46070255c13f604e14260219e50cb0337a08f494374350835b812368b1b059fa1bb91bbc8d4603520357c1b360d6a26970d5e06b3836689a5c11e90a22862c42a484e1527ca8a370517812442828091b46b7235bd0d7486a106a3035381ace06d103748376c1b3e0e170477a2cf9167e89db063da10b00b1c8760459393ff83162152427e40c7b438421c250d420d4606b381b440dd20ddb06cf823bd167c8b3f44ed810b00b28058e43b023b3d117c05064222012d0141e098704bfa19b9195c0672033a013044cb4112816540b3e46eda1a841ab40d7a06c7824e927cc8bde02f7044982689397823d214450c5893c7059fa376d0ddc8ddf437821a841a8c0d4b06a7035b80e100d8b037d01c001b5c0c7b49e52241c16540a1f09d9a26bc17dc4e5e08f4891b42481370823d218b10a92044a024904b9427660b3e49d00246d1adc86ba4350835380d540d8a036a01be40dfc0e172745062c42a4811281bb686ee46efa1bc10d420d4606a5835380e100d5606c581be80e000dae063da10f8944c11e90a22862c45950127018f68522438421a8436a4152408940b3e46eda37790d4206a406ad035e81b7c06e106b5024e90a9008ef4224a15082aa44a2866fc11e90c5888ee46b3a1ad11ad486a106a301a901adc070806c581be81b560dde06ff831ed167c8b3f459504a4048dc4b94944c11e90c58846209b021a900d700dde038502cf9167e849a048da2c6c18f685921dad047a4288a1ac01acc0d6a036701b400db20db706dd8371c0dcc06e8038104a08261a863e097284d2d163c1347167d047a4288a4cf4167e8ddb437721a841a8c0d6e06c58246d0a0a128b42f3098b823d2144518ae862c42a48112816360c8602c60322c0c88091b427201da51adc8461075f230380d4204784355036280da806fe0216010f824ea052242fd21d79141c05e804ab827ec0980866e466f232b80cb00676069b034ec0cf2063444df2327809b48c2a0c910479423d214450c5892df458f04b9018f68708470ba1a841a9c0d8a036a0376c0d740b3f448da1248124e09260247011e1138e042c075f24b941314052243af2283812ae04c04337232b8199e0cd7048321278110c24be251814460c588c9a02c90192809dc11ba08f4851143162152408940b3e46eda1bb91bbe86f04350835181a960d4e06ad035b81b7c06e1038401c381aac0d7706c581be80e000dae048da152018f6929109592239c117404900248814c825128a8a44d78146417dc088f064da155815b614f20a22862c42a4811e1150c05420950228dc145e0502050381844179e056a02fd22ae80c9204ee25250511431621524089409c7024a2184410fc856a026c02ae80a448a1b064b015b8237411e90a228927049304a2509b0087a0ebd065a197f05114316215240a44898a032602f3c2fd411a476b4275d13368cf7432d0ceb834ca32dc338414450c5884d0029122f9c191417ea0a2284d802f304c686ffa49bc0d48430208f486fe46ffa1c010d4206a406a581a801ad40dbb06ef8416808f08b3e459fa126886d411e90b42862c491821224246a10c04352037781bf40dff038502cf9167e85940595031ed0b180644091d8423c0bf08be745cd016a024860546490008ef82a484169086806a04350836bc0db805320a8906f1437a21a841a9c0d67035310b2823d24779093406a406ef0b3e823d218b123fc91de435201ae01bbc0df606ff81c28167c8b3f45870246d09240b1b063da2c9c0b240c970909a423d0de286f44350835381ace06a6082d04788200a16850a9205f845e7a16a016f41202482d2212c0d4086a24350835180db80db6029e0544823c22a391ad68d4b0dbd047a42d0a18b10a9210c0435201ae01bbc0df606ff81c28167c8b3f45870246d09240b1b0477231ed1ace8d6b464b81a841a9606a0037881b7820b4108f0547217e116f42f3e08028d4706b5036ec1bcc105a084790ce823ca11e90d700dde048da2cf9091c0b1e048321428497c14c85454100508f4862c42a48112822860b3e459fa2c38232a8907024d01650126e0b2a08ce21a901aae0d87036301b241bf40dff0385031ed0c880bf742fd21744175e108f45f3a130112fe86f1437a2255812ce06a106a7013411ace06a602612416809908476441b843e8200a351c0d600dbb06f30451920b4461e0802847a48c184541092408eb048da35b90d7086a10352035780db80de6084782a391596083b08c3047a423a023a822f486a4035c0246d1636092622f311740803040148a8223a822da86a406b3036ec1bcc108f02a3221580ad811ba0802862c42a48361c0d8c06c906fb037fc0e14109b463da17440bb4108f42c90325c0980897f4379217e912ac096706a302f3d0d64098a423722619109e269e228c86a4084da423d0de286f44350835381ace06a622890d4706b50416823b416851bb68dde46efa1a840d480d4b035001bc41b760700082d0440c211e0bf645fba2a390a8c8b9a05bd110c832f232fd195c065a032b0347819be112545d302ea85a7c1301223c25fe18f68c9a0a4505114291244604e3c10010b4084ac04ad0205912de2d3e09d826de12dc04b605a7a256c40b426184c5414450c588dab038501489191631ee0b428ddb46efa1a841a9606f103800440c2d9425685a7c16850c5885e002f085fa823d216850c588d4706b501b641b760de608602416808f090df0874816c90bc005e1031e031e80bf4891b437f21a846b7411e90c588c76063b831ac21b4091b459fa35b90d42376e08028549045d022dc0a64433e0802847a42a48124812368d6e435081ba40b1c8acb022f0432854542a390a8c8478441d8215820b41979195c0672033a013044cd43779217e86a404678351c859c10051bb68dde435081a900d400d6a06dd84168082c8478441d8a8e86b504168477c11e90c58848802ca03e7863dc11e90a22862c435c036ac0e14091b463da281c143c148a08008ffe03b901ee840b4100109480eca102d047a431621ae01bbc0dff03850246d167c8b3f45fb22c6c192e31ee0b428baf02ed05b2823d24170316411e5175e05da083f8420820f68ec60765107c823ca1c640e3841f208f28e6e039d041b8483411e508f485a14316241bc120c906e452301e681ece0f6f03de105d83cc906482002333d0cd28cae032d019b80cb204c044bfa252840b411e90b42862c427b01e841e9407a902d921bc520a6379a08028867021a0416823d218b10d408d47435081a901bb606b8038502cf9167e8b2702ca031ed1636246e08008fff03b703dac40b410050b4285464547229bc0a70102d43520351c1bcc0416452f05b28200a408c0a8c8a8e429c040b50d480d4706b501059107611e20c588dde06ff81c28167c8b3f45938154818f686440bf1047a436e236ed0dbc86a103520352c1adc0dde06b582cf9167e847842ca0124848dc2419102c8669432d0659823ca3ff81e9c0fc6120d0511465582fd9167e870046a58ddf8200211e50cac0ccf040b21e601ecc241a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21267 25362 == neg 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21267 25362 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 9 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84)) (b6 : f 6 = true) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [13, 17, 41, 47, 56, 65, 77, 86, 168] := by
    by_contra hno
    have : (neg 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 13/2=6 by decide, show 13%2=1 by decide] at ek; simp [b6] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b6 : CertH5.Sinz.extAssign p w 6 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b6 b8 b20 b23 b28 b32 b38 b43 b84
