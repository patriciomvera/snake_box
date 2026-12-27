import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462601) (leaf 119307817394325))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528088969221) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31338833174537) (leaf 31338833158153)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 103915996995733) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 105015642841239)) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128106595147913) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929432590) (leaf 131406606508239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132506252353737)))) (.fork (.fork (leaf 140243660158007591654981776) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076883)))))) (.fork (.fork (.fork (.fork (leaf 48933972369477) (leaf 51133264076821)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254343)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 135804653084887))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 119311441764553) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364353055)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930162520101) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 132507057856721)))) (.fork (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 65427854778423)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615707) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4325683) (.fork (leaf 4243781) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4456919) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582)))))) (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302)))))) (.fork (.fork (.fork (.fork (leaf 38521847846) (leaf 38790381618)) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39595999320)))) (.fork (.fork (leaf 5046837) (.fork (leaf 42149421623) (leaf 5227125))) (.fork (leaf 5309055) (.fork (leaf 5390985) (leaf 44968337983))))) (.fork (.fork (.fork (leaf 5571231) (leaf 46444913219)) (.fork (leaf 5751477) (.fork (leaf 5833407) (leaf 48592659017)))) (.fork (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6021709))) (.fork (leaf 6103631) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff2f2d85cb8bcf6de1d038d038d80e780ecf03dc03ebef1842899144e8ffe07ff9796c2e5c0fd703f601c781c7c074003a083b5c0ed807ac03de03de80fb80fba07e703f3c1f8e87544252027780a32051a2f2b02899bcb609ea1acadd6687ff03ffc1e9c8f574b975e1d85132289d1ffc0a9f2f0ca26ec10be0a46032401928ac4c8f8e46f7a1be10df286fa46fb22c780d220d26034a01a581a5e5b6f4352036681b6e0dbf06d3837681a4e06e5036903558159c0acf054f15af43e74289d1ffe5e0f44df17874137e09b70523814900a4207e203f201f600eecd94e456716dbd94d6885fb0a50a276f07a1930136f778a144c8ffe07e701d511376085f07c722c78b1c68aceb6df5dff0b9702899144e8fff075301d401d1c0e97039201c040eaa0752474d019301377707e144c8a2747ff8239813765de35acaa19300fc40fc603f201f940e340e36039e039e81d9e076807a703d3c0f7007b907d781f60b1d258522da7a2b3edb7d6e2108f28a27462323ff8bb685db642c881648164e0594071701c600e720e7603b201d980f4c0f6b03ec81f7808f808fb031201d4109485d1542c296189163e46af429701f810ad0586042160216c200c8c9b033c819f81a1e0aae42ab375a17f3d75951e7775e6144e8a470290826f8137e1782020037608b41c8ace056b02b5c0bf855f42ed0220381c6e0e3f03893485c383411e5ab1456006ecb1762cbb1a8f6b07dd823eca9f91d1209f40e1b039803aec0f4a0f5b074ba3d7d163f7456bb1654f2bb070e3a073f01da80f540fb603f403a99ae655816b1f96dbe094a0e0603820393c1d740765076d03a39ae697456144edd65427d01c301c360e5e039801d701d7607a507ad83a5d09485d1542c282c781635686e0a60060815cd56c9ae570ffe2eaa238dc1c740e7e03b501ea81f6c0fce43f405cb81d4c989c2e8aa1614163c5a1e0f8b0a2742d7231191ffc5d2742d8816c80c0006010301038fc0e420742074383b6c0f5c0fbe07ebb74f90b0a172e2e8b075585132289d2e5c0755425217455b09ad86a458f815a0b0c0852e07eda216c642a8c9a464d832dc0cfc0ae64573a166813ce22fa1ffc5d12470f01c401cce0ebf079f01ed80f788f7b2e8d05cb8b44174620b0a172e0513a3a6909485a2c650402b3ab09c10010b5c8ffe2e77a1294094c094e070301c101c9e0eba03b281da41dae8eda2e7c22b3815ac0ad70bc10289d2e5c0e8e6b9a027780949554e2e5c0e8e6d163689cb09ed7344763a15a010bf62420800847947ff1717910ce04340435010d81bfe0e07070d0387c1c5e071c038f21c80100c0404047b172e4b9a007126e6a0c04485e88a2742524dbb851331ab50b1c09eb1c8d05680bc103919b9908585058f971cd10bc1c06144e885f1957a1969193c067a2e5e0389db8c407014252013e6679492c0494645dd51c70a27456711afd15ac0ad70389371880e0284a42e56a1614652362aab9528b0f042f8bfd1957c11e9144c8a274723213e410be555403832277c09e45c7e470b21c25175645dd45fb814101b8e86e44372a1b991b9c8691069301a500d2c0d2f034c81a900d880dbf06fb835181b2e0db6036f01aa80df20daf069701499a97e050e12350a264513a277c09e40e164384aa8210a080a1e02871525291942899655ed554032ca1969196c8c9b064f019401a0c0cce066b033a8151e8a8e452f013c9539428990940085e1c0d38398200211e51ffc5c20422902298114e04540380039381cbe073a03a023a18b88c5c48456702b582e5c0a27439221292b09c5cb8b4581c92144c85852e19170fd150c585144f5c6a88735215a0b86e8ab62d112239810bc58e08c3107366e1301c91b1b60b1fb8530ace056b02b5c8d708e6a6e1301c91163e0b1a03a2a39bd0a5d634a144c84a0042f0ae5c0e8a858cae83172e0513a3ff8b7de5c0d071f01d040ea884a42e0922c7c163c0fda6c748f8e87ff15ab4b45c87ce45675b20adf605e08b7e05b6f456702b3c7b085c012e0121c880e896c8e809570020e0b6e5a08f48a276dfa2129081b69961202a213e40bb456d52b6c2245a04741c940ea2074c03815bc882b45b6f84cf96e51b7c485852d1122b3815ac1782131ab25c010be55722d088e9e8200a11e9b6de8ace0567815a0b7a08411020902458122e0e3b03910389913bc17820723a176a04756e58b78c072503ab03a9c1d36075103a601d3960223a7a0802847a4513a2a7c089404a42d162209808aa04560244812281cfe0744040b81038120e04860735a39b936bebac60377237791bbe9f43426281a441a4c0694069d8367c1b4c0dc7034e01a9808900a9e0834821ec838e8476571c0501c09f20856179d05e0a56b41ca0b4583a3e1ffc0e3e03a081d51b71a5b6f45675a2e87ff02c78b71285681f1d0585b4730ffe07ff81f881f8c0fc743f201f940e340e36039e039e81d9e076807a703d3c0f7007b907d781f601ffe5b7103a936bdadabc289909416906144e8ffe07ff96aa4b6405b4507e303f1d0fc807e5073d01da01e9e07b903ec01d490f98db4f0bc101f9909f25b566c68a217c4542efd21ffe5a0e2c25a217c0f88c85702ed2ef88513a3ffc148c05251acaaef89b1d206f96c68864043e24289d1ffc5b3d03a081d510f9c84a41e45d6ad823d2289d0c985b314244812281cfe0744073731b086f52da0eb4470a276d9196cb1094856dfb64f0ea703a603a7915ac5a0eb4550a274252168b1adb963460eac8f9f456b5a2c8513a3ff81ffe0ab62d88a18000e8807ec43f2a1d590c984ce12d1622b5caae41f2279160a2647ff03ffc45425ab62d7f83f5c0e8207ac07bd03ee81f9e0fc76b1103e39ad1a09eaae570fff2d7503f181cf40f4f03dc81f600ea4d72d442f81f11144c8fff04ef027a813be04f203f321e651e3c85da77410a274623b6b890c620632073f83a9d09496aaa144edadd43d701d3109496ac6144c8a276d6821488148e04a4039281d44b5708a86056b8b7fc13d43abab58259002d0716b292f045a400e8d0a266d1603a6c0ea25ab844ef027a81d5c85daae5d0ad72d5c36af11d0e0fbeac275ab92b09b31b87c3d31b8735c1d5498dc1d3a1ffe072803b423a3d9cc368b208f48fff024601cc41e9e874c663756ccab09d8e88200a11e9144e8ffe07ff81040082204120437021bc08700916048b838d91c760e3e439081c88121c070243260129045425a8c038a22b58b41c5834442fd84a8513a2ad82f040e47427c96a1115ae5a0eb5074c6e1c4d0a264513a2b5c0bb43fff2d3d15b5d5e968504b307047945132215810ae25a6423c223bd1934864e464fa1160119c0c9b064f019400cb20cc6033281980b4b8070857fe02d6d16b485982d2903839087855044443139385132221c6446d50416d3a38390a182ffa0497a2cf85ad4289d188eb85058e3a1bb90d2806910367035bc1b760def054d2ce940b508c6742a00283d79d410bab96c289d0e4ada0e0252013e4adaacc6eb4471782051323ff81fb4ad78458f816300ea88faa42500217ad1243ff80ea88a27425258e8ac25a217c49361d3a144e84a4058d58e882972ee6842fd84bad0f96871b43d632e8d5a8568042fd8c98bc15a1783d023d1d0ad0085fb0c1263542b40217cb4220750074bad45858f8d5d10e8b6182144e8fff04db8291c14760a3f0290826f8137e59fd2cf5238bc0e320e7703ec23ed8b28c1d46080085ae47ff8293c0a500e1e038801cc81cce0f3b07b581ee11d34877e6c743632d0b0a0568042fd7308200a11e91ffe594e420801044082408670437021bc0872091603800386c0e300e36471d038ec0e420722040b0206c0908090e038121c211c1c843c07ef21fd1b2a0178202d722d79188c8e476b6ba215810be25a64713232690c9c8c9f4328a32990bb40c9b064f019400ca40ca71fff819e40ce20cef0346019c80d0a08ef423c36545159e044c038a215381fbe87f247f523fad0fec8fee6cc281c59b2c8d982434881fe91b4c06d606e383fd939d42e3802b703fdd16f687fc42df03fe91ff60b6743ff03f990970438007f3a18a115be057002f2055985132119409e41c2a0b5c8b5e4623365910d2206a206bb036981b8e595b4e750b8e01fde847245bda1fe109d005be03fc8138016ce87f1425c10e0009c2862854dea18d01bd68694b1990a9f069f836dc1b7e06f4023322d6d0c448c170b3d05ae45af21ac41b4c0dc7171c02ded097c05be09af07f0aa79a639858f85e08723c3ffcb28a593d439001d100fd007e543ab364fec7443ffc1c0e076843b503a3d56208b1e0bc158fe87ff85e08b1de592c46ff838681c3e071a438e038fc0e028e46438322c7c25c85554442f871287ff964341f8c07e4039e039e81e9c0f4f03dc83ebc1e0e87e643a921dd908785554442f896994c6a07c4464d2327d0bb43ad1064d819400f988659033002b3c110ec876b1fc8a86131a96421adaa1c96b1d058d6075381d401d2e0e9b03a61639c3a4c3a1cb1d01d56b1f0a6356c792217c163e0fdb95ad58f26c7423a1c1cd6872a442fd55483aa81d216ac355521ffe0e37073f01f891d4cd732b1d1056898b14a089c7330112b72a2b3c4ba49822144e84a4058f56d88513a15a0572e589b2c6c07248513a1c91163404a425044c878513a1c91b0a204a4adb10a6f65030ffe07ff898ac5312b8581f8f0a9f8d4d0e9a458f07b18200211e50b5cd8aa4294014a81c3c0732079d83dac080a0e9a458d02c780f6887b164a52339d19d48c9b0328032bc197c0cff065b0b4902e74045057e4920805f901112080084796c293626d0868086a0380acabd163e0b1a065b239190e2a86500675474f8200228990b5cd88c4253025381d1cd734458d03b1d1376474f433b2329c19ae130a080084796c3922298114e0454047f023fc1cf60742039222c7c163407454737a16b98e9ed5014673a182019360d06068b9252416ce853a67c1585a2c3016188b0d4586816912d5d00b183aba0eaa8b1a1f570a266c3222c686ac9311e144c8f47988f0750458d07d18297161710ea08b1f6a670a26635ed853862323138189e0ea6458d03e9d0a5c173a930d17824c6b0e6a458f0724874722c783b041d55163c3e3e45420401423d35fe9aff6d8294208010440824086e021c0245c0e4207144b9702899144e87024252026ec92dc583364b495ecdfedc289dadae8e4762eea371d40588691050782f3c1ad6266e144ed8244b9703a3d09495b7eb03c873407b3a5cb8144ed72f1d375817547d236fd0d220dc722ee85e083f0c289913bc05190b97125b8aff88a276c02a3a1c0e4ab7a942521071d92d206a443a321a441b8f1776144c8a2752581177413d4574447ed83ab909491d0a1cdd5ddaafee289a144cd7622bfb026eeb96c11e9144c8b5e4623b5f550b2a0b2e038c83b381ede0f97547d236fd0dc086e24348834980d2c0dc7036c81bc0637e0bfe45ffa3c190be005e2026e0e52916f6b94942e20bd95ba745ce8144c85ae64b70c868af768711039a03d9d4d58a4a318a90be5517fc8efe42f1017a87294b949432ca297814be0c9b05b3b1f410ce15dee0802847a6bcfa10400822086e021c15ec038a4289d0e0484a4af530a2744ef05cb80e0484a42bd39036d3408899f39cf0a274252125a4adae8e47577c2bd2d280e7d0e0802847a4513b5e4108aa045607372dea513bc172e0392a129011dcbfff24b487468513216b9aef08ec652518c5485f2a8bfe43ad217880bd4394a5ca4a1965193606702ba12297814be0b6763e8212f00880051509a957720b970289d1d3c84a42643d6d88623a928c49600bfe5110017c873680c6746fb234bc1aac2b8c1ba9a277894a0496995ad0a2647ff81c841d0e0edb03df03ef80fc88f9e58a90be55494624b007872178817fca220026e0e5298f9e05f002f90e6d00cb2a75543bca326c0b30043c067716d5a006a176a34ac92dc3b0c100108f288a6045391aa11cde87364473a14b814de065e42a2a1948675c3b79163e3a3a0fd48b1f1d4d48200a8b04a4941142f394a10fff03f23bf487ff03f5c0fd80e3e03a081db00f580f7a07dd03f381f9e0fda6b58a13184660840045132289d1ffc08e602521282009f207ce4567958880a320a36028a828bc6434374b58b4a3e39aa8c04020220819650cb4a916064d832780cc8066c068b8331c19cc067a034702618adec84de141187868200211e50b5c8c4647ff15a600f0cbbdf04d3a134516ce8bda0211018a15b8a0bc62061848283ab01d301d4e0e9b03a883a3e04ec1c140e504a081d8d4a082643a3e5c1e8d584e9411389e0e4255541c1d047a4244812281cfe0e6b43a33071d15ae05da7fff4e306b09a2b5c3d0c3ff86b2a2d7847ed215a0163e058c1b9bb25b80ea88faa453b2f6b8200a2d7920b456ab023c28375ad400414453f8d4580ac885ce0bed0a2647ff1253113741de21ffc4a080ea9040145af2989c20b420dd423c35a800828ba6d453f95a65257411e9153e04610232024690b3c05a516ad0b87152f0a264513a3ff8791609ea02790277c1fb48790479b2286eb3242899144e8ffe02170215c99c225a643aa232690c9c8c9f425202778163c0c9b064f019400cb2066e0332819c40cc00cda03460b490ac90566044cf8261c145e09ea02790277c0982359507ed21e411e6c8a1b2b320bf7c3bc4289d541085040c3820d78513216b9188c8ffe03c32221c6446d504021d0b69d0ef0898602860f810134e8b6745ed016f80c5086342b1aa1a50219288ce5b8b0a264513a3ff80a2a0a2f026001304ac7a843c240b8dc783bc4289d1ffc089f444381e19130e04de04c78778854f81aa80d680d6e06eb958b4098a05e81337047a4513a3ff810ee043c08082c5983bc4289d188e864803250c67a6248217c6e968a26428c8146892e0496e1a479555062d2865a464f0333809e52d6e15ae09de0513b55fd136e05fc04df826f8ab1455f42afb95801ac0a885fabeb04796af523dac11f654fcabf5262b43d883e180f400f8f03e2ccf1aafa957a91ed72b1a0eb80764abd50f3b9587040045132203c08100e7b03a1039a90e52885f04f555548200228990b5cd5dd44a70253c0ec4876043aca217c110e5546028a84d1aaec9567d0f8a885f95770a2642d7216c40f7c0f8f47cf23c390ef28887042f810f0655e8659432d2326c193c0656032a827a81fb6d5b123e82105414be095a020c21160ab700a2642790277c0f22a9bd1e6f0401437a237b90d220d2f03480353ea83c1005144c883f029c825bc2e2e084743c8a233813be0f3754dea1bd11bdc8691069781a401a9ed316080085ae6ac72293c0a50052903d8a3d991dcc877e442f810f0110e54696a30a1680167f3a222f04558b290c07c1a6374cf185db81cf80ed207a903dd01f680fd207c64777a217c92db1d0e144cd55345db81cf80ed207a903dd01f680fd20f9b43e3226ec99c20a26442f925b4691e554624b7014680a2a04f204ef8eadd0cb2865a464d8327819340ccf0336033b81a2e0655032e033380cf406882aaa12d6c130c383f2389cb5f826347438200216b9aa8084a604a701c980eb8076403b121d8110be0a2644ddcb238338219c519360c9e032c832fea84554f11cbc07a0442fc70f8513216b9188cd50942d80177017740bbb0627039ec1f3487c5442f826ec0800d5102a8d2326c19340cbe16920eadd0cb48c9e033d154780abc85390204a21daa89410010882323f2a8904098513219640cf23169449f95445647e2d47452f8aaf8537855e867ba19f119360c9e032c832fc5a48c5a62f0553c25a48bf2608f088ee421284148513226e80878227e0b12474f4297019d142062b9e144c89bb042f8215c4b4ca62b47c303bfd5b4e0887644704006a3785ae8200211e9144ed4724204039980e840e6a43a2b52a90bf40bf722eea2eac1b8e86e44372a1b991b9c8691069301a500d2c0d2f042f81a640d4806c4036c036dc1b7e0df7034f035180d5c0d9706db01b780dfc06aa037c836bc1a5c54925a8e952fc1234d3bd29fa8b578200a11e9144e8c474483028380a4cd1e542d48191018ce85a8463ba1878182c0adb28be2237808288461043d1893823d2289d188ed48f448315270a4bad25c4314819040c42af9045070217ea494289d0a38085f05132289da924d494450f3351a910216a6879428990e5289ba97e70a264513b5181a914850e66a30a264513b5208a5b0052644dd8217ca8e72fce08f48a264513a16a4126c05a62754023b969c408ef442b026ec97e6ceb709ee21411958410010b5cd45e4527814a01ed6080702028d4c03d8c2aed19ee867c464d832780cb20cbf169204508c52889ea9a414b629f74100508f48a264513a311d0894538147b703eec1f0c87e069e895055120c542c292eb42a00a3850434288019080f048621426e01bd11bd48deb437b237b90d220d26034a01a581a5e0d67035b01b841a6c0d4f042f8131416aec744449301248132e84784477220d8084a219a144c8a2762eea2eac1b8e86e44372a1b990d220d26034a01a581376085f035201b101b7e0d4606cb836d81b5e474468f2a0b8823d22899144ed3f142fd117751b8e86e44372a1b991b9c8691069301a500d2c0d2f04dd8217c0d4806d806db836fc0d3c06ae037f01aa81b5e0d2e23a222d5d6a3a091a67db21470143e0511a7b952d829f72217e9f1c11e9144e8c47448d34b080d548d56429321a501a5e347aa6710a264513a26ec8e88d3d442870277c797c311d1a7406b406b701be4098a0c6745e7af6285132289da77c149a08f485a929d614ef4a690893602d3024e89d5008ee5a71023bd10ac0a264513a26ec8e88ceb709ee214129ca411e98bba8baf06e3a1b950dcc8691034a01a581a7e06a4036201b200db006aa037c836be940411e9144c8a274623a2418a7268bf722eea371d0dca8691034a026ec10be06c406fb81be48e888a0e02932191018ce8c77460b813c878dc2899144e8c4769c4949710c5206410310abe41141d4e0e144c8a274623a14700c8850f20775a26ee90bc100508f48a27454f81128a4e287be07c7a3e791fb6d2b229a3216a4a6b0890629b014971a230851c287901a501a740d5a06df01be40b50d12029b1011e109288419087d0a264231527285132289d188e86290320818855f208505a4e5047a69a4224d80b4c093a2754023bd11dc8a6f042b028991376496e24a503ead08cb49ca08f4d2561235047a4513a311da57652c6296c01499a66c091a5a3d01aa91aac86940697949001bec319e144c8c47424a826ec10be531769350c7e19d500694069381a681acc0d7703600379c1bd60622431c1454018ce8def437c21be91bec8691069301a581a5e0dbf0377526f85132311d1e1c8887298413d510d280deb0311218e018ce8def43488d35511b54ace08028b5e4623a2a7c0c525240434a034f81abc0dba03708377c1bfc0b5742cc01679a5c085f805ef819000c4286f446f5237b90d220d26069781a401b8e0dcf06a782ded6a3a060c049da11b00828c955441b820d82e4c2fed0c8a85e20617939dd1e6e853913e94e818623a2a7c0d8886c543632363d0d220d26034a034bc1bde06dc06f5837180c42862245abad94673142899144ed2c2428752b3823d2311da464891a431481aa90d29490208f48a264513a2418a4bad0a82821a287813be3cde08f48a2742fd02fdc8bba8baf05d58371d0dc886e54373237390d220d26034a01a581a5e0d3f035201b100d9006d806db836fc1bee069e06a301ab81b2e0db6037f01aa80df20daf06970d474a5060b57694422418124e51e50a4d047a4513a24699f6c850e2fb3047a42d4949fc9f4c246a144ed27a0293214142e2e1e46144c8a274623a14700c880c67463ba305c09e41e46144c89bba4c7069e035701ae01ad40d566abf0c47431482f98a48086941bf42dffda89d47340f828f6703e834858a46f4922a11348829d50513d0310a1889a28e51509ffb06a84354a1aa91aac8691069301a501a5e06f4036f01b941bec062158eccffd85132217c09e409df078d23cb9541047431dd50b5e4623a1b941bd606214311219000c2c34e116f70a27428e1487ca44651da023d2311d123486a84355235590d2206940697836fc0de8511806fb02d5d633a188a08f48906290e142a2821c2899144e8a1ea3af0c4742d481910a1e40eea442fc743823d22899144e8c4742fd02fdc8bba8baf05d58371d0dc886e54373237390d220d26034a01a581a5e0d3f035201b100d9006d806db836fc1bee069e06a301ab81b2e0db6037f01aa80df20daf06970d474a3ac851c28ed02469a3ca85a903220319d18ee8c1702790f1a823d2289d188e8b5768572124816740642050f02b6c5ed2d236144c8a2742870277c797411e9144e852668e7824699f4c4fb616af0a274282b54f823d2289d9fca501b68ba217e817ee4fe746e3a1b910dca86e646e721a441a4c0694034b034bc0d3206a406ab835ac0d880dbf06fb81a780d6406b806bf836181b6c06de035a01be40d780daf069713d3ca346052642488283a8b24289d0a38047a4513ad474a3280b57685721248124c0510023c2131410ac099ba23704014623a16a40c880c6742d4231dd9dce8c16060b82eac0c3c0adb0270945d870bad17c446f0105112fc0461026ca125110f413120802844a0477ad3880b08884e10cd08df1a9589dba857a16a49dce847a4513a311da2c486290320818851bdcaf90469781244141c0d4f023c2215a88dc11e9144ed1342754144f40c42862268a8016a10c30061a02c1023b909220526436221a440de542c2144e8c4746dda1b790d220d26036201be09ca2149a08f48a2742c1023b909220526436221a441b8e0def63b30a274623a1bd11bd68691034a037bc0d8c329918cf04014513a14709e9e50f2288c21a501b7c06e1037c816a1a23688562890023bd08f0b1d2446f0118462b21bd20d488d4f4348834bc1b8edfa692dc321a1a47ceb385af2311d1a4e069a0353035981aee06c003728379c1bd6062143113442518dd434e188e8c6746f7a1be10df48df64348834980d2c0d2f0362036fc0ddc069e035701ae01b0c06de06b5035580b50861a1aafb85d85af2311da1b60c6757c8037bd0df086f94310a18890d220d26034a035ac0ddc0d86036f016a16338861a05e702e3c637ae17616bc8bcf2866a1a500dca0deb0310a18890c14319c05bda16a10ba238261b770d8706df0376c1bbe0dfa02d422fed18ee8c170305142e00c4286f4589e81a4470bace7006bb035f811be04e113b7047a430c0160817dc89ae1bfb8c51d092023ba0af418729e9f42ae188e86e1037cb1cea773b42a0a12d410e16bc8c47459d82d5d1b7e86e1437121a440d28069606e3837ac0de006214311231b80c142e1017f7047a4623b42250c8450630310a37ad1bdc8694069781b841a9e336c16af047a4513b41d016ae8dbf4370a37190d220694069781a881b8e0def0353037ac1b1e062158ec81499185e0491691b047a4513a1248124e0526436221b190d22069403510371c1bde06a606f58188563b20c2f691b0401423d2289d188e851c0321014400c4286f446f5237ad1bdc8691069301a501a5e069006b381ad80dc20d4f026282d5d09240478442b0109492dc321a1a478105142f13ace08f48a274623a319d69120def437c21be50df48df64348834980d280696069781a640d4806c406df81bb80de8069e035701ac80d700d7f06c3037981a4e0d7706b50355816ae862142490249c11dc852644eb0d57c289411e9188e8a9f048d21aa10d5286aa46ab21a441a4c06940697834fc0d480db706df81bd01a8c06de0372837d89fce4ffb2773a18850c44b65118ec93ff49cc42d5e188e86410b5104014623a2068103e07c04310a18899fd8864102d42319d0b040c16060b811984774311d16ae8c6f0633a5a19a6ad3d3c8bbb3b9e08f48495048313e590bf40bf72773a11e9144e8b5e45d782eac9e9e0b7b46e3a1b910dca86e646e721a441a4c0694034b034bc1a6e0d3f0352035ac0d8806c8036c036dc1b7e069e035701bf80d6806f906d7834b86a3a4fa605abb3ed90a38049a050fcf778200a311d153e4f54449da18a40c8a846c046d816790c3c041442b70119008f088370af3047a4513a311d0b520b4702d3024e8126c056e0633a149911dcb4e2031c014185f08119a08f4cee767a793e41127409369ddb047a4513b3d810a38049a050f93e1c5f38869169ab0c4767b802d5d18de0639031121bd11bd48dee4348834981a5e0d67034e01ad81a9e04c517b1023bd10ac496e190d07066759c36fd0dc086e14348834980d280def035001a981bd608ee5a71018850c44b651060b84668513a311d9ea4862927aa21a501bd606224637818e016ae96f30a4d06e108e80b57a790221589e9d3caa98dc1eca08028a9f2783a11b09e7486f446f5237ad1bdc8691069301a501a5e0690036e01b841a9e041445aba69b023c42d79188e8a9f0310a18890c2c06401a7082ded1b8e86910352036dc1b7e04785a668b578623a2a7c18cecea806f7a11e10d220db706df81bd1a67c11e992dc321a0e0c93acd098c4ee82783a24d811b40499278921a501bd73c22144cb7e8263703bfd0f2c888704b70285870aece6e5a494c6e77f30b5e4623a2a7c9dda34d5434881a401a760d5b06e3837bc12768c675a8ea1a950d4c8d4f469301a501a5e06dc0370837b816ae8621674e0622823d216a4168e05a6024e4ee6a72607b2a63707c98513a311d08944ea80477a23b969c40856022c125b864341c192759a13189d6e13dc4633a27fc0a080def437c21be50d220d26034a01a641a7e06f4035901ae01afe0de60693835dc0dca34701a958219909c2083f04eb8b69c98dc0eff43cb2221c12dd3a6a144eceb1050782f3d7c451d0c9c981dd2144e8c47431c03058182e0526423321b151a4c1a82144e8c47435221a991a9e8691034a034bc1bde06c606f70ce9c633c16790c2ca82608f28c465957a19650cb48c9b064f032f80cd8067006638b4900904898604d32247970ae8c7e023ca31199a9e32af431421965166c5f829cee88d60423a1959195c8c9b064f01964197e2d24756f040056d38c88c655e8409432d2297d8b2c2d79174c2fba197c8cbf4330a326c193c0652032c819c419b6089e44c305b75c1fc31bc2cf43ff8094a0e4e075d83afc0ecc076a076b01db11db60ec6456b81d8510be0a2644ddce50831c0c67a4b80d23c92dc496d05132d59997be0a2f02790277c756e8659432d2326c193c0c9a0667833380cf44a9425afb2d6d087915960802cc8727182209c1dac076e076321d85159e968e1ffc4e27475d03af80eca0769076ba3b689b761d82144c8b5e4623a3ff89bfe85bc06030301c18be0630031501fb10f9089de2709a41690d208691037a018808c9411e99c020b5a45ada5e080fdc8620437a21bd91bdc8691034b034bc0d200d9e06a7823bd269c11e2144c93779aad0ffe26fb22b3c703a8f9b07b383e5c1e8c4dbb0f9d047a45132289d188e8ffe26e2a123009f409fa04fd8397c1e7c0f3f03d301ea81eac07ac42428243c0c5c07a144dd937409ba8852104f7813d824580b5a45ada65890d280dbe02bd05a88513a61b90d2806c69b950a27482d21a410d2206c404ef01499137e09be0d4e2974930dd36689b3ccd2e26d1936ac99c44dbb03d881e800f8b33fa144ecce866d4a148420b4922c0693a34b916b48b5b434a034bc36f806f92644a3738834c2edc0f5334ee144ecce84290828e813de04f69b43079e07bb4d92891602d699b362d6e1ffc0f5707e74d92a66e8c478513a311d1ffc0e66039d01cf80e80cd331cd50ffe269d83de81f740fcf07c7227782f040fda66bd241690d208d27469721a440d280d2f06df81bd00df20dce05ad22d6d41aef1569aec0b5a45adb35166b9436fd9aac869106e3a0d7823d2311d9ac8862902d3075689a92869103540371c1234a0d702490fffc23c411e9188e8c67459d9356941ae86e5496021a50126c70ea08f4bc555fff934f2350c10050dc290c2434a01b382192842a15350d17468d2326c194e06590331321d83520366811de916808f10def437ca37d90d220694069781a901a4e0d564bb9093611df0a274623b34b89a228a4e03db01ee80f62cce84290828e813de04f699890a274623a1ef81f7c07e907c7b33a10a420a3a04f7813d824580b5a45ada6df037108694035501ad01adc06b906df0375c1bb606f92644a5f790bac05d899650401451322d7999fc8a56052b83db81ede0f7707b3a1ec913764d004513a26fc3538ccec1dcf0a2657d911de84ef0289913764cf949b687c6a671133a081b68f86267885e080f92cb5794a10a2744df826f80ee88eff421e0221c644625a694d70a274c3721a5099c689bf816331da7d9148751f0f0685590d2329c194c969a36f81b88434a01aa80d680d6e035c836f81bae0ddb037c932250bac05d80834a371d0dc886910693034fc0d480d5f06cd035181b2f329224580b5a45ada6df037108694035501ad01adc06b906df0375c1bb606f92644a17580bb0106946e3a1b911b9c86910693034bc1a7e06a406af836681a8c0d97069704168994404c5374f0401423d2311d64244c96048d216a109240c86023b211c9085248ea0802847a4623a24180b4c09360633a11d90b3804664205020ec0a842a5e188eafa320eb0568263c9315d0b22073a03b283b380f4a07b607db03edc1f7c0fbf26370f97827d0397c1d74075e079f01e980f540f5603d703d781e8ccc590b9d125c0144c885f1a47925b86acccbdf1d5ba28bc09e409df032ca196919360c9e064d0333c199c067a96c7173a042fc96d85af2311d982a860006030301c1d0c0eda07ad83dec0fbc07e80315018b261bc2899988c051992db042c190aa32690c9c865146532326c193c065206538339c19740680067d81a165f6c11e9144c8a2744dd8217c92da07ee427c8188109e409df037a237a91bd68dee43c921e710d220d26034a034bc0d500dbb036e01b841a9e0b5a45adb305c123485a842494ad2823d22419a9341001144c85ae65a492ced980e84a604a701c980eb8076403b1226ec10bf2c8e08008a2747ff12fc908100e4e0733039ec0e80874225fda13e6569c28991376085f0bc10289d0e8acb5744df91d0c394c10010b5ccbc84527814a259a429bc144c85ae45878151109e20a5e029702d9d15b40c26057d215f90b40235e144c893f16922a650197c8cbf464d832780cb20cae033e029bc080085ae42a32297814be0b674204ab51c113cb56742a8b0ff85132289d1ffc09bb042f92ee50ecc0f6e03ec81f711f76178203f0213e48e8b2d5e144c8c4647ff12e3d0c4c0edb03df03f5d1f3c978c423d2289d09f245dd65aba371d0dca89bf04df01a440d280779478721a901b7e06aa021e08b95110e0b5a45ada19650cb48598064d83278197c066406638b4909452139166db0a2747ff12e040f440ec607b381f391f34497024b705e080fa0cb4b027ccb57851331af492e0496e1a4782899144e8ffe04ef01468145e09ea02790277c56203ab7432ca196919360c9e064d0333c199c067a25b1a3dd81f9c87ea58d4226fe5abd2a5096becb5b421e451282002102514be35de0a8d04004201014e43044a92608f48c4745d782eac8bba91b20372a2d6916b68694035501be65294289d137f2a5e144c8a2747ff02edc0ed207ba07e7a1fa47b08ad1e426e026fc1dde885f9593040042d732cc5149e052805b301cc81e760f6b0403b53184ef01001144c85ae5588026ec10be4b224253025380e4c075c03b201d89691e130a08008a2642d723ff894f04b0307eb81d001eae07dc07e701f3992dc321a1a47925a49298b74b4263010080a720546452f02d9d12ec04c2428d013c80962b16958ab0cce851332b447d90ca50034a01b9495a6178d23da828992f0407d047af81f8092dc051a028a813c813be3169479323ce90cb2865a464d8327819340cbe0336019c019dc0d17032a819700cf40688256b21318130c4ad803c42221c4bb31c4e144e8a1b95ab47431ded0a274c32b84e996b8a26846f88ee85132289d137e09be2564239ec0e84072944f54743a56192b050fb20fbb25358eeb83d405e0a526428996434496e255d827a8955f2a5e1f348eee43c2210f04b4e8887032ca196919360c9e033803379311c3e791fb687795fff810f04b4e8659432d2326c193c0cbe06638b49094948dbf4370a1a440d280def06f5818850c44b65124ee0faba3a183ba930d68a2642d731f3c0a3405150517813c862d28659432d2326c193c0c9a0336019c019dc0d17032a819700d103e0405b3a29780a8c8539113011594130d1c4e08028a2747ff039980f3c0f6e07bb03de90f7c081a2534a26fc1dce843c0bc146ab9f6421a500d4206a606f59298892da1f0208f48c474310a1889941a4a1605ad22d6d94768c6f0483024d827b888ee44e3815d82334c1091274c1be7d9086940372837ae510c3d688e861dc608f48c4745ad22d6d0b304a29251da19040c4286f4453781a44929406a824b58fab823d2311d153e46a10e799276d500a86224310a1a441a4c0c6f06db81b780b3c85a8424901608477411e508f48a26424a824d8090488ee4281284185af218890c42ca0d250b02d6916b6bc5546f7a1a440ddcb84e188e8dbf437121a440d2c0def03780319d18dc2ffe188e8641032002d6920102ffa08028b5e47ff02ad893ae8a4e052b0295c0a580a5a073303af80f3c0f3f07b703dbc1eec0f7707bd21ef81efc0ad60bc1101282e7449ed125b87b28513a217c92dc49e744df91d0c773c6fec144c84f2078bb27701ed4a775535c811940dc0a68715df052e6da1047a4623a1aa01bde412a16bc8c4747ff1261516f40c0606038181018bc0c5f031803a181db40f5b07bd81f7816d6062a03f622b58934407c844ef05e08144e8a9f03f7305a10bb4062044df81bd11bd686f646f72ded00d220694034b034bc0d2006a806b38367c1b4c06e106cf0353c20b404c5054f02d6d3b9071c2144c856804dd846a908f48a27427c818810de88deb46f721a440d280d2f035401b841a9e0b5a45ada169412348492059d011e10fac885602970161892dc2a3e144e8ffe247583f5c0e800ed703b603d5c0f5807bc03ee03ee81f9c0fcf24a2a2b384c56973a0bc103f6909f325a20d0ab21c64354820922d496a248b4969859d091aa41002c3d62741001144c8ffe07ed2146810be04f21b9bac868929884020263124710cb48cb6464f01940199c0cd68df104014306018890de88dee4348834bc0d200d4f8d7d0ffe23a18778829730fb82d7231190c220c2670850a2651dc0419820ae491404dd828991ffc493a07c7323c506141001144c8568042f8c868922c17821ba5a10084542491c432ca1969196c8c9b064f01940145e04f2064d01958197c067006770345c199c0cde033d0335891e4a932144c84504228a21dc087804f254c30ce75aa8b164851321370144c8ffe247805e081fb4c8f107c7215a03c5047cf190d0dd2d0880096f028d01454145e394a432ca196919360c9e064d01958197c066c0338033b81a2e0cde0268a26190879114a41af1a92144c8ffe042b0217c41cc3e3a15ac48e844ef2b108513226ec0802847945132289d16bc8c47641b215a0909c899f243a221581134044c2447a2ef8177e05e00318818c80e7c076903d481ee80fb40b6a05b70315818b42d1e43e3296991476052103272327d20460c9e0328019940cc0489e459f016940b441d5a0eb88760512361dc8424121a910d4a86a6428601a441a4c06940497a1ac41afc06f203648377c2722046a0eb9a2fe90f34840a02ed012f8bf0c100508f4844a05ad236fd0dc28691034a034ec1b4c10c9456321595085404990891047a4623b036d90ae48751ba9a121418ae1bc64200a289d153e052104df861b90d2806d1036a036e80dc20dd7054f02d6d0b3c9d290e9ba885a4378a27a0438289d81b6c86b1ba9aa3e9315886e142909901823d2289d188e848c04fd027ec13fc0eba079f01ea80f5c0485062b85e080f6084f902ed1008d137e47434b5506ee46efa1a440d28069006e381b3820b4106941bb047a4513af61081b69a9c0916062b016b48b5b5ba9a641132f88485077da27bc20b488ea0926a34b90d280d2f06ef8373820d2c6fe08008a2742d73205510be48134527814a00e640f3b079f03dac0f6c07ba0833015199040077e44df0c5498bba17821eff04794673a33a919360650065f032d85a481cf42f03043c044b13f0925b81f1a3b8c2778144ec80745db81da40fd22d1e44df9021d1dde843c23a746ab8200211e5144c8a2742d731dc58fd284a604a701c980eb80eba03b201d9420cc1bf602612335938329e28151a21940127c092e03aca32d8137c0451421e11db8757d1bdc0b5c8c4663da2177017740bbb02ef03138189e0e7b07db0419837ec47c323e401e118f9e0aaf452f91f4112de0440044f278d04d351c40200419e50cf48c9b064f032f80cb42d2472950a264513a26f87078c5dd8f6b0a27421e03bb9137e47bb03c22a0dd167d1dba144c8b5e44cf91e6816f6a8fc04f507ea8200211e5144c8a2745af31e15114c0454047f01ce80e8410660dfb11e790878072944df91e71133e479a05bdaa3f196bd1e208e9c1d161cacb1e568a50b5e454f817c00bfc8bfe4c8382f3c173e21b95072216900b4a0691141f01a90153c05645a8b1e08a2ee89c590b3117a2144e8c4663b8218940c4c0fbe083306fd82f040fdb62ee89c595df0a8e542cc026fc137c0b3a03bcaa374787492de06dc289913d51d3608f48a2745af2311d63ca31bf45f38a0dd34d405fe42d201708179e0c6745bda42251bde8df642e801a500d220d2f0c09a351c0d4c0dbf06ab0286c16b6891a4249348d82c4a8f18587c6bc8513b1d090b2207e0483306fd88bba2ef844df83bad08791aae8e1c470f239f2131a355c28990a34051504ef813c808a28659432d232d919360c9e0328032680cd8067006770345c0caa065c033d01a2019d4098602a711c4c30d647225bc787e18513a2d7920cc1bf61471aa3d88bba0b7b479d21e2117d4097b050d8a0dd505c17fa0800b93f1b5404099b7c84099150b1288513a21d810ee043c2382a1e941ebe877144dfb018990d0e0fd144c851a02790a98408a0aa34032d232d9193c06500667033a95264100508f48a264513a311d09f409fa04ff0397c0f4c07aa03d7012148d2eb21a0bc101ec10a340a2f04ef813c81e2cc6d6421d010f0707e8772441f826fc2150aaec4362212c98acc289d08a2c4f0032ca19690ee48c9b064f026fc19dc067a08542bbdc0a9c06c545ada34980b302f6d42f1055887ff01d0515ac39ba1ffd1aea38a411e20a34c4a2144cc6b545c9071e456b0e2787ff01d0115ac1cda0cb28cb6464d819401a0c0cea60110f86458f0750838922c78380c28996b2a0a2f8d290e6a42c7074586dd01b84ebd4289d094810574c7f06f446f5237ad0d220d26034a01aa0500a06e115c60b5b83870926c3d0d035206dd0d290ad0461342c291981156c4661234511a0d8c4a1f82144c8fff038d23919706a8b1f02500701a33c03d7c8cf80451465b2194019d4d59a144c84a01692319c0757428991ffe466e07a70efd109402d2443a9232f98cc6d5d20b180b1f1ab2119a05f84389b1d3f0a2642500b4911d3e8cbe4297029bd697d19143a2d19640e8a07e0072303d7c6434465745cb46252322c6468200219650cb48cb6464d832780ca00c9a0677033780cf40cea1f0f22a3d151c8a5f053b8409a31d462f8200211e5144c8fff04530229c0e788b1f039221280457c239e0800847947ff821a80e34b2af42c6032d90e2a865002972723851323ffc8c528b1f07a701469dfa428996ac8051a190d44f0823ca2899188c8fff02c9016501f5e858c058f81f450ea0852e025018a6823ca11f811fc0736456b2d608200211e5144e8ffe07ff916c108a408a6022a011f811fc08ff0380039381cbe0e66039d01cf10e7c0740474301d158bb80736456b092c0494645dd138b30bcc0b3045e84290813e04d8e2f955459a1cb10bc40b3a0256039bd0a5ca00e5036a8e5430302ce81cde852e02ba233f90b0c0c9e033a0a8f946c0b5e9150811450cb2865a465b2326c193c06500336033dc1a0c0d0e068b8337819d405ae46232efd816ce853802a3316f0130e31eb0264a263d0c50855005eb02ae918f6097f17370a26428a816b9110e32af432ca196919360c9e0338033787c08efde16bc8c4747ff03ffc8aec8c0606038317818be0630039001c880e880f5b03ef018a80c5807ec43f2a1fb9643445985a47911d62ad43e7d15ac44f0423d22899144e849e02500b4910eac8cbe4330a13e4193606520310219e40cf006f446f5a15380d2206940354037bc0dc20b5a45ada42400b30091a455722ce80a5c1f5a144c8ffe07ff915950e3807a903ed03f3d1f8cb21a22b403e6d15ac43f67b09348f22ad311d20c743ff88a868e07075d81d980ed88edf590d11525691e454a0228a19650cb48cb6464d832780ca00c9a032b032f80ce00d17066f033a887f044766383447483590a264513b13c1093c04a0205cb14f8200211e50b5c8b5e462323ff81ffe45124433821a810d604360240012041bfe0e1a070f838bc0e34871e47232cabd0cb2865a464d832780ce00cf706830345c19bc067a18f5813250c5085e205e382d9d0b9445140713a2b585e1824a305bda2ebc4436be5617ac05380abd04004623313ed0f3c0f6e190d113c589f80451432ca1969196c8c9b064f019401934066c0338033dc1a2e0cde06754496a23a425a87ff03ffc8964859103d281f611f7487e1590d1138081460451432ca1969196c8c9b064f0194019340656065f019c019dc0d17066f019e819ad114a88ea047945af2311908a28659432d232d919360c9e032803268197c066c0338033dc1a2e0cc7066f033a887f0098718e0ac7ac0b94053803142e12417ac358558f6836fd0dc28482434881a5013bc0dc706f582ded175e06225973030680fa4a8220f1d04004623311b1454231280228a19650cb48cb6464d832780ca00c9a032b032f80cd806700677033dc1a0c0d17066f019e819ac0cea22402d599891443f804c38c70563d604c9429c018a10a8c8bd6052f81540521c157a080084794623216480b280aae452f82a1c0812844187090b5e47ff03ffc88a48718073b01e981f5e87dc623787e0a2280a2696922c8ed197c8887064d81965957c3e59175e0bab62a9444a470d81c60643440a30513211450cb2865a465b2326c193c0650064d01958197c066c0338033b819ee0d17066f019e819ac0cea21ff828997c3c972e02790ee390800847961f18a268200a11e9144e8ffe07ff90f6d08aa0456024481cc01cec0e7a43a0a241c090c0746590d110801cdc8ad62212011450cb2865a464d8327819dc0cde033d0f8790b9409de2212a291c7ffe172e20e38725977baf0a85132289d093c04a081270a264513a2ad8881c849e02500b4910e4a8cbe427c823b919360659044f221f8110e0e5744df37f78513211450cb2865a465b2326c193c0650064d019b00ce00cf7068b8337819d443f804c38c70563d604c9451b014561cec28990a2b0e4e3c50051a0200211e5144c8451432ca196919360c9e064d01958197c067006770345c19bc067a1f0f212e00a2a04c244ad0102514ee044021c53b708200211e5144c85ae61bc28a8462500451432ca1969196c8c9b064f0194019340656065f019c019ee0d06068b833780cf40cd606750efd816ce85150279013d0874a43ac425c0130912b40409453b8110009a2a8da04c710ec08714120a08f28c4642c9016502ac4289d1ffe3b8e43d303ebd0f04bde71f2d04795f02014e0771c847c047d90e110882c2ae08008c46431422f58872c04094220bbe0852f8dc48167efdfa080085ae444390d340812bbdd05b3a17b086fa1352188c8440025e01351870025f277b70479462322c980b282aee144c8bd7050d04d48200216b909780b9a18818409851323ff81eae07dc1ba5ac8680a340451432ca1969196c8c9b064f019400cac0cbe0332019c019dc0689068b833780cf40cea21ae211002e5c1717771d0a264b970145409e43b8e462330d347c3c84bc026a22f5c77ae0628480821791dedc16b90a723bdf30470ffe07ff90c1c0fd8071e071f01d000e82076c07ab81eb01ef407dc07dd03f3c1f8e8f8e47ed2b5e086688ace218ba6278513a3ff88632849e02910291c09482b8c43aa21aa10d548d56434881a501a5e06ee037a01b941bec20d70310a18896ca20faa45870b804483c1f3a861c8acf190d0dd2d088232231957a19650cb48c9b064f40ca87ff01f39496824b0082b8835c466283761ffe42f2216d2219c1bfe0e07070d0387c1c5e071a438e01c800e248e46456b816380bb442f3216f05cb8380d0b84513c289d1ffe04520380039381cbe0e66039d01cf10e7c0e86073521d1515ae058e02ed10b810a44fc8285bc172e0e490a27427c84b91137ccc0a144c8a2747ff90aa01f8c07e5071b039e80ed00f4e07a781ee41f5e07d803e221f9977e885da024f024fc09402d2443a9298d4197c8661427c8326c0ca4065903370336c856c8ace02b5102a14c4c289d1ffe186e434a0377c75a207cc456782279110e09870783a1325137c73a2144ec1c34334a19a919ac8c9b064f0194019340cbe0336034180caa0cc7066f032d884fc8705039403aec0ebc0766076703b580edc0761476fb01dc83583ab7056b8176808a2889b47632fc8949460521027c8c6fc1d1ec2160eb52db30513a2d79188ec1c5212fa2dd8177c0bbf0318818c81c760e7f03d481f6818ac07c647eb3063815ae05da0228a226d7b08ad1e45fd2291c0a420ddf434a1085a0a74289984b0849e049f812820d541e781edcb492144eb1280228a226d159c0acf2025021f8848e852205238129062fa40544b970b98d6ff7004208f48a274623b036d81fe417d202a21768841888e6211ca27ec13fc410f1e8d0401423d2289d845a4221440b8241c1cdcc21604c38395d7a44263e0802847a440b0206c0908090e2112908583844289d137c3844451d2df18513ac044842c0987207521325131e8521027c017880958c52e080084794221011000904840944ad011640994855208310400423ca11e9144e8c47454f8176883d089fa04fd827f80e1c073102428315c1e8c874c5323013e4804686224c3726a710d2804420220036e80dc204824204a2d6d0b30059e448f2306c08b83c5a080084794513a16b9188ec09d427c8fffc838e40a0438a302393538844202200efd80904840945b3ac7a012b405ca038b213295c5632e642f101a5017f486e1037c817c839d62d6e0802c12008f507c8456bc0748513303691a0c86844342a326c0ca00ca7032c833180cdc06600653105e9093c093f0250098d4831c41ac20d523d6c0fbcb4921d7607665a49418f456782279110e41a4456bc19fa0d121e7a05250681830c3e1e833a0f8603d040bd8513b064909f40e1b03980d5911ebe8efa427c86a700bb4cc0a5a4887a6205c07e09315c18c83d481f69692506200f420f8703d93fdba0c29060d81381f860f3c404a8149417d1692213e81c3607301ba987a2838c039d80f4cfb3a62500451444da2b38159e087e20b4105990b220718073b01d980f4c0f6e03ed03e191f2cadb3602307c856e3bf1f8513a2d79188ec14c45bb02ddc177c0bbf0318818c81c760e7f062b01f195a3c8fd642c701768148e052105fd2377d0d28172e0753a4d74864cb6cc809440690b971051981fe3e1e08f48a274623a2a7c825a870e03988121418ae07a143d823d190e9885da0252013e44c8c186e431121a501b7406e105ada16791836b9f2801ac12a206a3fdb8200a11e9144e85da208a9027509f23fff208f1028108aa045611dd0400604726a71088028514204aeb4912b404d009850a2742910291c0948408e0392af18a08603bed137cb7560800847942210110009048409565d01164123c8aa602652255c12be9a8e08008401423d2311d0b2c0b2f038c839dc51f48f9746dfa1a440d200da602b2a2b1d17ce0a7f078321051088046a6144e878044c3826f86314898f434a012b00d9c06e506f583c690c428622460d3fe483d0c04ea05da2b3815ae262b47c301e82068c289d0948172e0e9d40bd0228a19650cb48c9b064f032680cd80670067b834381a2e0d1e066f3ec682d7231190bd80bda05b3ae76831442899127f02c2144c851a80fd04f91d1f0a27605821c601cec0750427c8c0a9137c4b925a488cbe4330a326c0ca4065903370336c113cad4744438261db45c3db85a488cbe538ea2e58513ac0a9137d02260e4b024208f48a274623a31980e320e77024401d4509f24ad60e4a84f91fff88ee83810dd4c74f4100508f4881602420f0c438a4dd4c25c83a7a144e8b5e45bb038ec1cfe07c6568f23a9d0a424db662503fd90228a226d159e087e16d9c07583b0a163876fd01cd7e3e1f2280d2405f42c881c601cec07a607b701f681f0cb0111f2d0a27438281ca00ebc0ece076b01d851dbe85da137c3f2285132289d16bcc05745bb038ec1cfe3ee60f8d404a202981f840f61003608f4c04f42460277a023c277a026c3e1dfedd005d1f0e85da7ef30734079f8be843e0411e9188e8a9f200ba1c380e620485062b81e850f608f4642ed0dfec2e5c074c4c37299180d280622436881b501b7406e106ef82a785c700b5b45ad216795c9e860c057501a445eaa0d9a0d718bfa8513a2a7c0a4caef70362a363916b68d26034b01b700de02e600b3d0a276005a291c0948400d5731a5cb80bb4072503812f1883e4a1d19ef5cff6d800e07460723bf448200a11e90bb43ff4422a811587ffe08ee489906a443532353d0d2206940697837bc0dc20dee05adaf1545ad4100508f48a275ff4a2058090807145e18a28ec147e09be7f950a275ba98fded137c33024c0b040145af22ded0ba20ba705ff22a59153488375d2f0e260735bc91832ca196919360c9e064d032f80cd806700677033dc1a1c0d17068f0331c19bcfcc60802847a451322d79188c8c475fbda21bc0872081b071321c210e28bf43044da1108146c0515027a0277c09e40702470ba1c29537a86f446f5237ad0dec8691069301a500d2c06b106bf036981b8e0def06bd837580dc20ddf0816836785c700b5b45ad2a2153cd68a96454d212f80b300b3e0643030680bd405c80633a273d0c680458023a013b90c203f7e464d83318123c189f465fa1989193c0ca7068f834698abc31191a2e0d1e62af0a265f1e3c918200a11e9144e8b5e4623a16440b2c0b2f063301c641cee0f6f02440316c1f0e87e1547d2c5f57e860dbf4370a291c147609be1d5b8226d0d220694095a83e5d10fc0690035101ac41aec0d7e06d30371c0de406ce06f588375158eae380e7502ded0c428622442701871183404be02382fe09ba987d0832ca196919360c9e064d032f80cd806700677033dc1a1c0d17068f0331c19bc0ce6033d01a39f76c33980cf4068e1f0eab6cc7e3e3eed438281ca00ebc0ece076b03b7d0bb409de0513a5dd9148ebc620802847a4513a2d79188e8a9f02de03018180e0c5e062f818c00e44074405b582dbc0c54062c03f721768187c86f446f5237ad0dec8691069301a500d2c06a8037601b241bac06e106ef83678571805e905ada2d6917fe8bfa44df02fb90b4a0560048d22a5915348b3a30bd0a264513a2d797dc68b76071d839fc5a3c8a470290bcc69f6da1cd01e7e0f6e03e02be840bb43ec64d593eca42c881c601cec07a603f022778144c8a275f66a291c137c12e4456f37531f2d0a2656ff8c0a915bcfac1159efb1a08f486e1604b04004513216b9188cbbf605b3a28d80a2a3e0404c38c7ac131e862844ad025fc17ac040942208e0a914f43abd463d8b9b82d72153877ec0b6742e50f8e87d5007467bd9047a4513a311d0bb43e7f1f430fa5913f409fb04ff03d197bd2887e16ea85c5c1e2c84f81bfdbe619f460fa400e282ee015c60c0a9302c11e96022aef702422f0a8513a148809f0354f5ba9a5c5c3854100508f48a2742448205c120e3c341cdd0400423ca11e9144e8c474523828fc0a4209be1f30a12241cdc8e575ef4a1100088417170204a12091cb4895a18f409a180994a691439c217880b382e2b12040bfa8200211e508f48c475f26213f80e1c0efb5e4ba5c5c08800442078b210250904b1e80b9701e910e988465060d9a7d82002100508f4be3d4437810e4102c0484038a21c217c4004b81e772110078b21026144cb011097226048513a2d790fc2a8fa42ed036fd0dc286e2434881a500d2c0dc706f581bc016f6be26429081889183417170f1d0a2758bea2ffd09f005e20a30878e8513228b9ef34eb342d741e840f8c076107c381ec80f900e26073583e180f928a2642d72efd816ceadb31ef78f245159e09de028a8277c09e4079643c62f809110e04b877bd04004513a3119130e0eff4c340c7ac131e89be0314225686040840945d785fb908820a7a0372a1a51927c289d0a440a475cc707b003e82391d808c28990a2af75e137cc54a080084794513231190a180a1a0241218a1166c05e4031b2e9a909948559420b39c28513a3ff87b908734079f83ddc1ef48f7e03d9219304d588b1e02c703a6d572e1f02144c85ae5e830261c0992898f42f102f1c12ae0b6742e50f6ed13d4d656144c8a2747ff0f6440fd80e3e03a081db00f580fba07e781e190f9c8f8e5ed3092d049603da545238415c414483761ffcf206144c8b5e47ff092c016f684ac03c828309144e84f8060d09a180c4486f446f5a1a440d2806a803708ae31acc4289d7b083d7f438281ca00ebc0ece03b701d690ec28ec65e22826f97cac289d16bc85ba03c2a26f968f4289d7ae007a103e0a3e1c0f900e26073583bfd137c315242c285e084c6a88e663050a2745af2311d7a988c0606038317c0c60072203a202dac0c540f0f47cfa4248137c31bf43772377d0d220694034801a880d500deb15c60f54d163c3d4d5b8f0c3e0d350855d201887ee4e430ae5c3ab4100508f48a275e848f4e110de0438040d81c210e2889be05f38c6fd5be298e3026ca1bb9143606910358897e8513227a808f48a274623af4b10b2a0f0647cba26f817ce384920190401423d2289d7a3c8489040b8241c1cae8e6e43a3226f8786284f802560e5a8513af4586022078044df0b7a05718172e7921047a4513a311d13f609fe02428315c1df68f4644df0b83d15bc17174d470b1e02c705e094034100508f48a2747ff0267c79ae84110437810e4122c0917071d838f90e4408160242038990e28864c1e7722c780b1c070255cb8e478513a16b9188c8c474bc10efd81c8e8b6742e5012e009a8971704ef017a817ae070a5e18a7b500c50a686052382d690c688096144c8a2745af23ff8798a85ba05bb839fc1f9e87c643260b479148e05210bc103f590b1c136d47ab0a275e462291c0a4805211e46af2f10ec2bc452eed0401423d22899794e8455022b01224091407440735af1602f0407464b8b813d013be0e5a4392a1cb911dcb704537b0a265e50a1f212f042dc709c7210b85132f25d1f0eb1cb4bc101b850fc2869402c7061b9241c28992f0404f4131a8f2400f4237530f8313c5074f21d31808c3ff9e444f2292f04d6561ffc3c7103f601d040ed807ac07dd01f3978fc3e3a5af08b1e15cb8754851323ff82f040fda56bc0f1d46cfe84f4132307548513a3ff809f017170f21047a4513a311d78c08595076703efc1f0e97821c2481f850b1c2e224806227b80bd4250d0f31040042d72f1440812bbdd05b3a12e012b4130a0b1c31cd55cb87468623a18850c448641633b083f1e20a1ca00ebc076e03b0a3b19788a24a305ff217a812de1352163c058e0747aae5c76fc100508f4bc2c424481d10102e09070735a39b9786c17820e8d0a2742c70f0c509f017171cb50b5e577b8bbe15e1485b45d2f0b5e4623af069180c0a2744b7813512e2e05ea03c922ff91bbe869406f585e080fdcadc7027c06228200a289916bcbbf842e5012f009a885ea05ff21bb91bbe8691034a01a401b8e06ce06f58105116f6971704ef013d013be09ea131a8efe514d40a9b482d01d300e948e9654de8eae83d0b49682d722d9d178e095b09950a2647ff03ffc1f8c0fc743f2838d81cf4076807a781ee40fb009de028a828bc764c843c1db7bbd08513aeae8623c14e191ec12f00bd81352178e04b009950c4645eb817b0759618a208008c4647ff0a36914ee0846029ca8b98200211e5144c8c4647ff813c809e809df04f503c790ea487995aca81f9977408568190d011450cb2865a5dc72326c193c1e28064d01958197c0670068b833784bc404c244ad8256863768409453b8110009a284d44423a263817ae05ec0b6e218a108d20b360905047a47ff81f114c6a29bd437a237b90d220d2f034801aa01a9e105a1c30023bd08f088da0231091a8200211e50ad0045158b20c7050cb2865a464d8327819340656065f019b00cb80cc7066f0261c0992898f44bf8256808128a7702a3214b8154e0460048f0b68c51b4120a144c8a2745af23119188e8fff0279013d013be09ea078f21d490f32b59503f321768175e0bab03e222ded0ad00dc74372a373964340451434881a501a5e0659432d232d90d4806c4035501be41a5c0c9b064f0194070c00c9a032b019b01a2e0cde066b033a8766e0f0744c3826f8143631eb02932d680314410010802a5e202612256c12b431bb4204a29dc107e0440054721051108e85850463823384774289d1ffe077644df8ec3d75e6bad5443b021dc75940a2647ff813c813d4287c03f3217680f88856802282a4b80cb28c9b51ad0a2647ff83c1d75a88a264513a2d791ffe04f2027a0277c13d40f1e43a921e656b2a07e642820286c175e0bab05bda371d0dca8691034a01b100d54eaee144c8fff1d6aaebb40f8885da54830a2642b40e5290cb2865a465b2326c193c0650064d019b00ce00cee068b819540cb8067a0344033a8130c04f2027a0e4fc6d504122144cbab844f535899d6804009323267d8264a263d154ce06e16ce98984bbd0b362db904794220011083e2641221ace86b446b521a440d280696037701b940df4903218fe857c157d38600a4d0c8f03248c6784ef3ab68567b1698200a11e916bc8fff054f8e9041e0eba6b456702b3c0ad031c756f401f310f88869405f38912c5b602fda037282ff90ddc8dde4348834981b3e0da606dd837bc0d6c0a9e1d368105174fe3a85048d221e8750e0b7b571c229f874ec84d504cba85e0083c1532179c0967133d047a4513a287c111e0526424c0565823d2289d188e8a0e05078246918ce888f05a705658623ab8e114fc188b44478855d158c8641057f8b4f853f822382b24e961d33c2899166c0a07123d0a2647ff813c809e809df04f503c790ea4879943f3298d4537aa9f4437a245e1c30428991ffe0a8611508c59009e404f404ef827a81e3c875243cca1f9974928585589d29bd437a237ad0d22069403540d63170c0e102144c8fff04cf8e6e80f988acf04438c8687400b9d305132311972948659432d232d919360c9e0328032f80cd80670068b8331c0cf40cea04c30e820738a847945132e8310a28050c024122cd8123cba1704d3217b063768bc6640905ae5d0901569178c35f416cf040042d722978105c0b67425e393984d3ae54062568ab70a8d04794513221dc44c08482429c8143072a0151a08f28a2646232e75072948659432d2326c193c0cbe0332019b00ce00d170663833980cf40686034702618146c051505178e15d134e8bda02f6018a163768bc61ced012094bb239dd463539c084b7825fc6312170610ee0b3602ad224790c6c853273850a26449f014585a488cbe465fa198519360c9e0329019640ce20cdb044f22619cc6c18a114340bda134f05ae45bfa5f18200215610ab4855c18c4a1088497c289d1ffe0ab61cd7214102e2e3c7a188e85f212242319d179c38511bdf0a2647ff8e4803c50321a1c9c0e54c0f88b983449f024fc0a2c2d24465f232fd0cc28c9b064f019480ca806590673819e40d020d0f03388336c0cf0098602a70e540731888971411ada7820023ffc625628d9455722cdd08042dc3189a0a8f85132e5290cb2865a465b2326c193c06500336019c019dc0655033d01a0819d4098602a70e5c10a2ae54208028fff1ca4a178817f686ee46ef21a441a4c069006b381a700d6c04c502662266d5ec48957020e010e812360414589582ab9107e0b375c9ca10610ae22a3e0ad4244b16d8390282d72297c14bc393945b3a1101871c5f1145bc19650cb48c9b064f033b80cf4054e0557a21d810eea35a144c844004b78cabd0cb2851527e736f9209105f202f8092a8713485ae4623a16f816ceb9265c9421a440d500d6706f781314718e319e454204b8716504b81c3a21a440d500d670262b87f823d22d79188e8fff0567015a00f88a44b16d80e4090be4385445e702ffd0ddc8dde4348834981ace0def034e01ad80df804c50633a13315ec4899b45c78249863bc100516bc8c47454f82ff90ddc8dde437821a441a4c069606b38367c1b4c0dbb06e381ba01bde06b6036483638098a0a9e1c6fa2f3c179c0c6745bda90610c820a7e171c22ea9169c04283bf30401423d2289d16bc8c47454f8bdb50998899b448301070123e04144293229fc42ae8ac642b221910169e8424058b015310b9014da08f48a264513a3ffc13d404f402790277c0fcc8752478f21e650c14096602870133112348d6e423101a500d7c273e144c8fff06b581bb80de80bff42b501f11098489ea027a013c813be095703f321d491e3c879944cf2a6f56ae8843a02c2814b9692c100508f48a2645af23ffc16f6a44846e3a1b95179e0691034a034dc1abe0d6b06fb81ad0098a04cc57b12266d08380926025b231dd13d40c170fcd0a264513a3ffc098484f404ab81d490998b860035b261e829342899144e8fff06bd01b100de805264261227a809e804f204ef8255c0fcc8752478f21e65183429bd447589cf823d2289d0942e16608f48c47449d019102894251848d415a83e24221c62d293f30cb30b5e42f80c05122445c585ffcc71d48820b5e45ff22ffd179c05f116f70a2747ff81f610948172e0ea3058e18db2ecd8314230385b3c2f9dc12c10e810ec087770190fff03f12c5487cd4100108f284340435044e8200211e50868086a0723211390b180cb6438aa19400a5cb17a0b5c865606830a8d4423c5c585fdc311d1bbe06f905fda2f3c18ce90894447b4c38567815a03e0c105848f41969196c8c9e0328019e819d438101aac214e00b102a3a14bc312b17f721628547c1001144c840956d3a3269194c8495049f0326c194e06590342826edbf3c311d0df20dfe1bfc0c678513a12902e5c1d32185ca52e188e86a443532353d0d22069406978371c1bde06e106ef8d30c1bdc31d9697b0dee63b334c363f127221b7c8a65008a0887e1beea289955762b87027a263587ff8df046fb00fc6071b37b29beaab47915ac3e6e0802847a5bd92104408240438048b0245c1c8e8708438a2383915ac2b870513a38995be285da028e028e97a5c2d79188e8fff06030301c0fca8f0f47cfa1fb915ac37b442ed0ae1c3e44c6fd62fc30fa08f48fff1bd42122409140e7a473722b58570e36791cd70fff1bcd8de411e7e0f6f03dca3bf91ece87c058a922b580bb42b870f650fff03af03b380ed0875a476323b7d62a48ad602ed0ae1c3b0c2779bc74bbdd47d4311d1ffe0a9f155d8ae1c62fa377007a783c1d0fcc87cc43bb21f1117ce05da05ff2c71d0ddca157434a01a440a7c0deb06cf836981b760621454f015950c822d3e6e9a376a55c62b7fc0f10afde0f93047a4513a311d6ea0b75303c023ba90f82adef02ed0bf681234affa050702d6d16b4852657a5a191009ac280545ff234986ef4928c30ba23b8601307d051e187c9925b8f8783d0a92087a343ff81ffe0fd703f601c781c7c074003a081db01eae07ac03de03de80fb80fba07e703f3c1f8e8fda44ef01001144eb71044db8291c643437261b94a78a06df20409420a8dc086d9edc76144c8a2747ff371982002289d1ffc0876021e010250ef0b6f9026f078685132289d1ffc371603c3213780a34d6ee0800b6f90204a1055b77416b90b98151a08008a2647ff0da580f0c84dc0f140c8686df20409443b0dc09b7d437b91a5e353e144c8ffe02c28b5e1163e0a5f03aa21281692cda65b78c3269193e8c9b0328019640cc01cf4169231b7820a821d86d9e0401451323ff80a3404f404ef813c86cfe845143aa23cd90f2086f446f7232d90d220d2f032801a401a9e0cea020a211b811dc88ef4232841681f548f8e429881618547c28991ffc051a028a828bc09e809df0279011450ea88f36432ca1969196c8c9b064f019400cd8067006770345c0caa065c066f019e80d100cea1b5703e396d50898644ad097882614100541ae8dce4960234bc08dcc79a188c8a5f02a322a3d6d3e888704d3a2f68156ec5da08f29e4756900832c0830848e61cb0a264513a3ff9b4742899144e8ffe04cf826ec643435aa1b46a1291050c28990a34da2a12b4263e62c835bb42630d7210d2806e506f58d9e11bde8691036235c7851323ff813be04f2079b2a6f43c842ad9b29c100108f28ffe1af981f396c20887616d3a1025092a0c9a43272327d0ca28c9b064f019400ca406590333019a41a2c0d1b034001a3019f60450443f01258125c364e0311218856ca20faa5b2903e394c5691520b0cd67a188e8c16179132e685132289d188e8ffe106b83e396c580c6745078d8d46b7a0a275a41a14990d8886c546c7a1a441a4c0d2f06b78a0141b8c09b6455f8b5b851322d790ba00b7b451b028bc09e405be15392a6e85132289d0b5c8b5e47ff014400b480beb1b0e2297816ce85ca05bda2e180c408c2f6b790a264513a3ff80a8c8a6e1b0a21a440d88d70e153e0d9f06d302a782b341001144c85ae47ff011450cb2865a465b2326c193c0650064d0333c19dc0655033d01a2019ac040956900d76d419620d7026123e3913be097a452f82e682a341001144c8ffe1a478c5a50cb2865a464d8327819340ccf032a819e8081288761aeda835c1f1c8a5f02a32277c0a70097a0c3c84c285af2311d1ffc06224310ad74018ce861605bdacb981834d7361ffc0c16060b83ea90f208531022f012b820c41b18144c8a2747ff0d7000a4c85040279079085132289d1ffc0a1b04ef8f368200228991ffc0778421e011450cb2865a464d832781934066c066f01025130e095a0517898f851323ff80b0a2d78458f816300ea88faa42500d671478c18f00a0c319e61f0359a151f0a26428cb16482002d5b42d7411e9144eb591188f0ffe07ff898f46b123f1e16b68b5a58212287c0a20412a1b560ddf037cb5818513a3ffc0c980c960fcd047a4623a16540b2c2d5e188e8fff054f811281e9e07d802b60c71c17fc8bff42f882f983d8abd561ffe357003f322c687d743ffc16360b1f1f4d0a5e052f82d9d0812853a0bc78c9a97f2854697f22c60c547428991d2e84a06251042e042f874e8513acc086a3a354e450d8287c0af4d2fe0800847942d7210d010d40e3f131f32af864d832f969245c5c78d4100508f48a2742932d47d0be2353d1a39a246909220a0e0477211e109880425046f825f84d7c289d63c234a3061b0d4b8135e84c44282013843960d4be144c89ea0fc1040519260f668bc117b39a95a11b011b425fa0802844a0477ad388084c219a08f48a9f05ad22d6d126c059e423288ee85fda5ddc26d4100508f4844a1a8b011250828849969c5040142120213c477c11e908940906024c81270088a34cc1a8321a440d3206a40477ad38843341005144e8b5e454f81a400dac0dc706fd810510adc06455a7121a950d4c8d26034a01b640db80dd6036301b841bbe052645aba2fed0b3c84641a74217100b8a15e616bc8a9f05bda17a50ba809962e93321708030b5e454f817100c180bfb46ef21bc11a4c0696036e01b880b3c2d5e153e06a406db836fc0de808ee45aba18890aec167a08028d6f435c21a441a4c06a40349023bd5ee423ba0d6806b903630377da2c437bd22dcd2ee18ceb4af0c45047a437c237d91a4c0d2f06a301b781aac348d42d40246909242d5e16bc8c474305031bc18dc0b5745fda16a10be206de45bda3498372437bd0df086f94348834980d280d3f035201bd00d640de6069381b95a384289913d409df027901f250f2ca9bd0f191c1944432a348200a23b908f0842508e50dbb436f21a441a4c0dbf14028b578513ad1e80a4c86c546c7a34981a5e280506e30b57823d2289d188e8c76028402d5d22de246a08f485a81a2c891a823d2289d16bc8c4743112188567a233dc05bda18280b880c6757c0037bd0df0891a4348834980d880dbf036f014990b50092716af0a2745f301440674a8bfb4bbb85268200211e51ffc040804538115008fc08ff0733039ec0e80874219d0221f86748344007352c76998142d79153e34015a1822f9c15ac1bf60c83883100bfc985d141f0170816f68a9e05cf85648513a2d792f04074545d782eac16f68dc7437221b950dcc8691069301a500d2c06c4035701ac80d700d7f036f01bf80d5406b4037c81af06764b411450f814400b50c7e208f48a274623a1499141c0a0f02820246918ce84e102d302f985428093b44db211b04bf4c5480e6c8a6f0623a5e080e8ab3c4434a0349c0d4206a606b301b941bce0deb0311218850c2033e00737acb99182c06160633a37bd0df086910693036fc0d7006de19ee016a18aac14b80b0c05464baa057e823d2289d120c0a1f19e82236808d833d1030e225f817cc26da5eae2d7a08028b5e4477a23b9083404144213026d90be20b7b5973030682334289d188e86aa06af01ad00d7206c606df01b841bbe06f919d92ca7062ea8a1f0293224ed141e5cc6144e8c4742620ce9463f08c6742d42287c0a4c85060b8b872c8311218e02934c904513cce886604ce8663b4085f1cd53315421d010f00e52b34f58ed039a910be047a45132289d16bc8c47454f8cdac0e6c8be7056b06fd834d4185d0c83817f9506e8bce05e782cf80b4809bb05bda422518cea83e02e802e7c0d280def46fb22a7830268d47035301a441a5e0564450d836fc1aac088e023902d6d1234849211dd0a6f051322d791376178203a2a2ebc17560b7b46e3a1b910dca8691069301a501b7e06fe19a82326c19ee0cff03448c959167c0b57587e0277c72dccc745134289962a43302039b239a914de09bb042f8289d16bc8c474bc101d15664886940355035780d7206c606df01b841bbe06f906ff0c629628eb29c050f81499141e0c6745f30169817f68b57449da2f38132c2f5c187e0111409b0996516f70a2646f5818890c428610198da326c0cb2051a08a10a26467f815f90b0c0e6f460db2b099720c5480e6cb30207352217c655e8659432d232d919360c9e0328033dc19fe0d060344819e819d4cbfe15ae186e434a318a82d7229bc64ac8b3e02a322a3914bc052e058782d9d1cde874542e50b8ac61c232e6434a01b841bfc0b5742cc0c3f00ab08e5b42ae178885af21b95712c289916bcb1da07352cb5917ce0ad60dfb061740bfc85c205bda2eac13d41d160e6c8a6f042f828990b5c8b5e5957acab00cb28cb64394a326c0ca00d06067501519151c8a5e029702c3c16ce8e6f43a2a1728175e0b7b46e3a1b991b9c8691034b034bc0d480d7a036201af01a5c306b0279072c851322279146e113a144c8c4644dd022790cb2865a464d832780cd80cf7067f81a241a2e0cde04c38c96192b411e9144eb29862eb05080a4d0a1f049b012640a4cb1f858d6226598724100108f2858519340c96d16340b1f05378c9e064a088a60453811500e8a8e6f42970151119ce8674464d8327819fe0cfe02bf230ec573c100108f28c46421b01c550a5c05444673a19d119360c9e067b8345c0cf40abb5895b257823ca3ffc0e180e5e07a7223e8200c8b1a064d83d1d19ce0a6f0297054487ff81c680e78c94263d60b3f0c5105ae462323ff8157c8afe463d2ff59911b215831e02f584bbac7e2144c89bb042f8151919ce8cea464d81940197c0cb616922fc685f30144026d41104110cb69e0a8c85500abd04004513224fc0a302d24465f219810cc28c9b0328019480cb2066e06738327c19b6321504c3822795a8e898f5901a20bc0a70151a19348c9f464d819400cb206601692089f86538329990aca3c110ec0877521b08ef420d08ee8200210b010b6102608f48c47456b841a524582fde05ad22d6d0dca8b4605a381a50123486f937db0a5e0ab505ae465f219810cc28c9b0328019480cdc0684066d8c7745b3c11e9144e8c47435501b840df20b574633a2cec23a08a1f1235088602d08abe8513228180bc81326144c85025b930d2e08290ad602d10928c30baa0de144e8a1f046d82d1c49dc261c178e04b009910ad760f90b5e4623a18850c44861806170bdd05bdc311d0c428582061706fb45abc39ad163c1c9608f48c4742ca816582d64311d1bbe06f905ff22ffd17cca2d2144cb1970b5d0be7056b0bfe8266213585fdc16b91ffe07e203f20b6796d384518623a2f9c15ac2ef705ada2ff91bbe9f43434a031bd3124289d188e84da588205268513216b9188c85dc02ef03bb91f3489ba021e013254e4cc5a618de319e16bc86e506f582ded0c3018861374043c14780114516ce8659432d22f1c19360c9e033603378130ec38a62ee289e080085ae464d034180812853216cf053961f12db956e5ab80415aca626315a37ae1ffe0f6f03ec23e1d0fc28ad75c4506e162db312b0c51047a4623a2469628e90894493018a40b502d5e16b48b5b483aa287d8214bf2508a28876522d04955fcd18a30ab50ce746752326c0ca00cbe065b0bf2408a284504c78021dd6d1c1a440d20105218fe18a2193c196a39e62d5e16f68ad649610ad605f38928c5ff43ffc0ed09776456b0ec687ff83c790e142f951e350a2746b701b181bbe108945e78283c13368bfb426b052685af21bd11bd68691034a0371c1bbe0b7b42f88bfb8200211e51ffe0482459ba19810ae20650020c2121862322abd18d62aba08f28a264513a31191ffc0fff027d027d813ee04fc070d81cc00eb80ebb079d81e780f4a0f4e43d401ea41eae8f5a07ad823dc11f4064c0b9703a5d09483098456702b5815ae07a243d0226ed878c283d7b9c21d814be044e4845854682af22bd8172e211e61f4289e0b0c15161436294c23a10400468321a1519360ca70673832996ddcbf4813bc30a81873ac3a860060b0f5fc90441022822c3d7fa43d7d163ec3760ae222fe17cc2fee09781346087813260bc4055005fda17a82af41001144c85ae44ef813c81e4e878a58372c2ed0cb2865a465b2326c193c0650032b033dc1a0c0cce066f0335861568402029c811040a8c8a5e05b3aa9255b64843c0264a2bd80aa02aee144e84514228210f010fc088703b8a3be90a080a1b02932a8210d888baf02fd01a44c2ac401914be0a6f0a8d0a2744df026fc1df487714443810f008a08659432d2326c193c06700683033784bc41346144eb07d44db81484137c09bf077d21dc5087830810228a19650cb48c9b064f019c01a0c0cde04c7a978812b404d1422010068567815a00f44984a0f41178260c5047a4623a61b924581069496021a5016b68b5a449b01aa80df218184322104a97f22bfa90a72c00e08028a2742820119411dc847848f82109409641052144c8a2745af23d7d09f20b1f180c01e89159e302a03d025ce813be04f20793a1e29605e8baf05d582ded23640dc74372a2d6d16b48691034a016600ddc3040077d2286c23a085a6303108870228219650cb48c9b064f019c00cf404d144d3a25bc0bd4100642ff221d814be05e20ab50a2758102a6f50a1c18ae1bd7047a4c37217682458069405ada2d6920ea893a02d311d08623aa6f51bd6869403708377c16b6977916b524a317740bbe1175e4192179e0b7b4c368bff8513a92c0496824a31804a291c57189ced48191057516b05ae454722a3d14bc053a16cf0400468321a1519360ca7032c83298c18436fd5fb01b8a0dc4af1308d921a580de0bc86172c17ba0cb28cb6464d819401a0c0cea5fc90fff033d01a08166e2aba144c89bb17e90a8e821e05e58507091a82a88abb82d722a39151e85382d2d04e113af043c131f06aa56f421a500dca41a60d888d8e434881a581b8e0def0378041a56efc339d19d48c9b0328032d808a28450443b011048034b77423cc1258125c2bee08a28450443b82218803410015f6a852e1692a21d810ee299417c9a1025196c85390328033a97b5cbecc5ee2b49614beb57a188e87b254fb81768152c8d9a436721a440d280def03708377c20ea8b5a45ada2ffd0b4c634e159c0acf02b401ec90bb49ab208f48a274623a1aa01bde091a42888c67856b0928c5ffc114508a088765a8f0a274623a1bd11bd68691034a037bc0d8c47ce0c448c7746f52349837e41005153e0578542b0aee8623a1aa11aac8691069781bb80de80df605fda18890c42864003050c6785f30c67820d0414843b021dc5a9e2d4708a1069c035b2f6282c5014b82a2c1005160c8b0742150541852d814b815dc1f4a08028a9f02250266d0998841c10f70c4742fc02f3c18ce86160c8b05f102ea09b685af2311d153e0b7b46e3a1a440dd406f402f4a31b831142d79188eaf30179d0a3f017fc8bff45bda2f3c1b8e86e5434881a500de806f90310a1900633c2d790ddc8dde4348834981b8e06b605bda265d0b8c266e188eaf214377237791bbe8691069301a501bde06b606f58266d0c428bcf030b0c6785af2311d17fc8bff45ef81744179e062157168c6795c621aa10d2206ee037a2df685af21b850dc48694034b037ac0de0bbaa10ce0dff49610b5e4623a2a7c5df086ee46ef2377d5c560691069301a501b8e0def036e037ac16f686224305243b971f0c4785af236fd0dc286e2434881a500d2c0dc706f581bc05dd00b7b45d7818890b882ffe175605f017fd0a26426e0b4955b40087716a7a8b785af2311d0d5086a943552b7a00d220d26034a01bb80de80dda037282ff917fe8bee45bda17100c8030fe16bc844a1760a16d05d2e0bfe42e88ba0d0c4286f6434b034d821942d795d6086f446f5a1bd90d220694034b036581b8e0ddf06cf02ded17fe85c5054b215e82a142d79188e86224310abaa417fcae9a17ff0b5e43772377d5c560691034a036581b8e06ce05bda2e380c140a96573da30b82a14171018dc064048890b5e4623a2a7c0ddc8dde46efa1a441a4c069406f781b240d9c0deb0311218850c2c0ba70633a2a59182c14da16bc85d202e882a690c428d9e434b06f68b8b8f1685af22a7c0ddc8dde46efa1bc10d220d26034a01a581b760dc7036e01b381bd606e202cf018890c4285aa42d4218600b00244916f707a10735838996ffc2a7c17fc8bff42f80b93d0d220d3706af835ac1b3406ea037a018890c180c1b02f4a85f4de2c100516bc8690036b0371c16f68a670306018891bd486f6469301a580db20d9e054da9d8c54b42ffd5c6ca22046370371d5c58188a0be00a7e0ac90b5e4623a2ff917fe85f212242171018ce862246f7a1a4437a42d790ddc8ddf434881a501b8e0deb05bda183031142d791f0ea8fa42ed036fd0dc286e2434881a500d2c0dc706f581bc00c44862145ff22ffd0b8805d116f70a9f05f382ff931c604da46ef21bc142ae8561069301a580db806e202cf05aa85678b7a56e9cae310d5086aa434881a500ddc06f403728a070188e8bfe4311218850c809c260802add908f50b5e43552b7a10d280baf05d59fc8828c8a26835421aa91aac8691034a034bc0ddc06e506fb02ff95ba02ffe08a28450443b82218241421bc08700e26438a22f9c31c6136a5b40291616d0ad8385af2311d17cc05f1110e0c678513226ed6da416681174247a0f90858e0fdd088602d0092f82d7231191ffc0aae4557a16640bb80b7e0bcb0409452f8a8f96db01f25162e3eba0b1c058c0f852d750b972635853d825d8423c1a411a4e8d2e434881a501a5e06ee037c837392064100108f28876043b901482002867423ccb638200411e5144c8876045b811450cb2865a465b2326c193c0650065f0331c197608e74467828bc5974120a10ee08b60228a1965196c8c9b03280326819760409423408e7823ca28990904ad4704678168008a08659464d814540cc824be1ffc0f8e42c70fda851323ff80ad02d6203a003b5c0ea88fda4250021780b180faa42970b49510ec087716a7811415a7682da5ac0972e1d2f085f0b972d45876381f295ab004514228221dd6a3c10010cb28cb6464d8194019340cea0204a29d8547410010cb28cb6464d8194019340cea1693040982002a65148741c900eaa0e8e075303ab90b182d2242970b4e54e3eb49219360ce7151f2d25421d021d810ee043c14868b4b4516e0450443f2b87864d8339c2a2c1965196c8c9b03280326819d41078453b054593928451823caa39c51343a7d163e3eba0b5ca7f5188d0400423d22899144e8b5e4623a2dd816ee0bb705df02efc0bc005e10318818c80e380e3b039f039fc0ed207a903dd01f680fd20b6a05b70315818b4119148d901bb91bbc8ddf437821a441a4c0694034b01a401a7606a2035401ac41ade0d7606bf01b081b4c0dbb037901a700d6006b6036081b700d4c0deb06c70ae305890858504ef0b2dd0a32051a164681f51597e0ea7458f82c781fac87c644f3815a00858085b029703c7d08128c9a464d8196419ce05444537029bc1f3685644563221f80938089f448d21415625c289910bc09eb03e3216387eb421dc0b3408b6123d0a274b9d0b1f10a382c4b023d228990a342c88048d2246c591a07d4565283a9d163c07c642b42c528200211e5144c89eb07eb216380f8c85680297011450cb28cb6464d8194019340cbe065d833a8090485454467829d811ce88b708130a2642c602c681fac89eb1d4f047a45132289d153e09060287024e80f3485ac4278816790b183f5a08f48a264513a2a7c0a4c851a162e83a9d13cc09eb078fa3f590a08050502c7016301dde891a43e321f510b3c043c02b4014b80b58845142d2832d91f3686500537ab9685132289d163e0b1e07eb21f1913ce0568078fab1490a08b13208a28cb64328033a8151c853a305d043c1ddf043a021e0266c777c2d6d16b48598059f0b0840f3489de05132b0f809e03a9e08f48a27454f8b0bd120c093a049b016790a4c88ee4232811900a12a583025b099a8200a11e90894091a4c10a12480a24847844772109408e485a204bf0112426cc2899144eab9003c2a137057780fd644f70b05510ac2b9b02170ea7823d2afbc12349821448d82498124e050a04cd83bbd08782c050753a64d80f8c856857550a2642500afdc516e889b4567815a010fc0440022103e6d0f8c9f1b453f8564823ca196519360cbe033201209088408cf125f0400423ca11e9144c8a27454f81254120c093a049b016940b3c852647cda2b7813fe0acf04438af101d4e84a00228219650cb48c9b064f03268197c0cfa067f8331c09048ada043b8247908b40459078fa102518360468029e082a431041005573688ee420d01194082884e1021309d7823d2289d18742b970753a13d8326c07c642b40ae6d10ac2baa449d024d8572a8526447722718270c11e912348926049382ce80924099b03ea223b91dde852e046f810f03c8e8ab60b51047a4477a11e111b4405613d6289a19d4151608f4893a049b02d1c186c276a144e8a1b026d227795c5411e953fa289e08f49821424e0b5a8200211e5144c8a2742d722d79188c8c4747ff03ffc13bc0a36028a828bc13d409df0279013d054c2292e0204a32690c9c8c9f4328a326c193c06500329019980cd20ce7033c834581a360658033401a000d140d1f067781a3019f6044442a701254125c04961537229b854e48b5f02df0297812f40bde0547a13090b0c0af702c28255c16fc0c7f02ab218a10b30063415998ac79177e05e10318818c81c760e7f07e321e150f348ea743260286c0948181509b50a2745af2311d1ffe0c0606038181418be0630039101d100fca8f0f43f721e710f24a75e03260286c3030a6950c4104014513a2d79559a864c15760ac40561a852c07b783d9d1dfc8e9b45f3aadb8513a3a3d09485dda144eaafb038a03e5c1cdc0780477521f411e5c8f1a474f21f2914360504025201194541098932f870a2745af2aba455c4244803a30391c0f108f3a5251892c014360bfe45bda1741057c289d0e9884a4310d0a27478321e6151f48be7050d845b8c2ac100508f48a2752240ab650872070242b221290c83c289d16bca0e44348836fc0ddc0b5b45ff212901756072512580b7b8513a3ffc0ed007b90783a1dd90f9887e643cca3c790ea48fa645f38286c0a080465060d8a100c2ac100108f28a264513a16b91ffe2a48455b015a815ac07c447e301f940ed007b90783a1dd917ce09de028d028d8145e09ea04ef813c809e807e643cca3c790ea48a1b02820a96510fc2a610204a32690c9c8c9f4328a326c193c06500329019980cd20ce7068b0346c0cb00668034001a3019f6044444970125854dcaa7245af816f814bc097a0c2aa2a3d0984858603488255c1f4c8d7a02328306c4e7c16b916ce84b105cd04c282d7231190a8c8a5e0297015540aa80b67430482b680c6c0afe430a0628823ca21fc38320482465f2326c0ccc0ce752950400551a011410cb2865a465b2326c193c0650064d0333819d404095524a297814ec151a523216ba144c8a2747ff8a8885480864c064b027a83f343ffc545e2a3b43f2a2b5c3e44289913be0a2644f5013d04c6aa86a14f42d9e144c8cd64e0ca1940127c86f2144c8fff028d027a813be04f2027a0a4b80f988f9f03e823a79163ea61e144c8fff07e323e6d15ae07c6428d013c949741001530e298954ca010250882a7f208f48a274623a2838141e091a4633a30bc17cc0645449b21bb83060b7b823d2289d0a0829bd437a237ad0d220694035401b180a4c84a251fb047945132a78c0904851a522d0fff03d922b5c3dcc289d1ffe07d80783a1dd90f8887e643cca3c790bb42694050d81410537a852646f5a1a50363411e9144c8a2747ff81254127c0450432ca326c53700e36073d01da01e9e07b903ec03c1d0eec87c443f321e650bb409ee050d813c809e80f1e43a921410537a86f446f5a1a440d2806a8036302469128c149a188e86214311230bc0c32a6ae144e8ad703ba21e5930d007c947c381e840f640e6b071301d8413dca6aa4d0c991e144c8a274279013d00f18874e4282012900a4c86c44362a1b190d220d26034a01a400d500dfb035601ad81af606a652890479451323269193e8c9b0328019640cc00482449f0221822843ffc4c561f320800847a45132289d1ffe09de028d013c809e8292e03e621c501f2e0e6e07a303b181ece0f1a43c023ba90fa08f2e474f21410143604a4029321b110d8a86c64348834980d2806900354037ec0d5806b606bd81a9852888c9b032c819980cd20ce702282a5280812864e464f0196008888495048d211880928a80542d4830bc17cc19160800842102100151909848a5e096304004200a11e508f48c9a065f010250904883f024a81051123484b2046381251133c88ee42722a0150b5205f8027506458200211e50b5ca91602412221808a08659432d232d919360c9e032803268199c0cd60675010250a720546452f02d9d0962097609850400465f2198119360650032c8327c08a0844108130400423ca28991a0c86844342a326c0ca00ca7032c81980194c04824204a24f810fe1142128e246a179c0baf17ff047a4623a16540b2c16aa519005fe45ffa2f9c175e1e220a5c2a3e08f28a26468321a1119360650032c8198008a2893e049f8482940daa20943d42ff917fe85f202f80178848d69d561f56843c02971e47823488479080089e85d582ebc5bdc100108f28a26464d032f80cc8066c033801a24081284824220024f80a18a30e16bc85c205e702ff917ce1dc208008c4647ff010f044c089860268a269d0978042205eda18f8497c1141305e840213bca2b2179e319e08f4a22005ff252a00be4091a536f21ae851322d7950b2a8960bc101f25510809df027909c595104079643c622d69183405a402d282ded500a86190693037a8310c289d16bc8c4748348a1d14d8ea7165441026fc18de0b5a42d20319d1bde869103750a18c4b0c74b616bc8b862fdd0a274623a9b1d4e2c89bf0637a861834227c4942ac311d16b68b5a53ba831bc0b4a7606144e8b5e4623a41a44e76a6c74637826fc50c20b5a53ba8169018ce8def434881bc4183e85c405c720488623a36fd0dc086910693037bc1bac266d18cf0a2654088a074bc8420ec535c11e5144c8482449f0100108f28a2646832341d0d088685464d832780ca00ca7032c819c40cc00cda0653282b822c091e8348835e84e7c311d1b3e86d2434881a581b7e06fa367f0a2745af226f817ce05fe45ff286e50b840b9f16f70b3e02d205be4c09c12090884050c044da21d80878040944c3025bc268c289910ee050002cd022ec48f4a06d175e5fba4e2c862246f5237ad1a4c0694037082d690b4805a5500b18490834841114f1027d005ada2d690b4805a513f3217c13fa45cb8757411e93bfc311e0800847942d7231190994866e466fa326c194e0cee067b015650a52059405dd854e823d22899188e89ea0279013d01d5c874a431129a180de88c67434882ced24e411e9144e8c4745fd22ff90c720a3f04df8319d3b028def424901a441af406ea037a096190c44278b04e7978b84b7812e43be4100508f48a2745af2311d153e044a06dfa1b814d8406910693034ec0d5006b106bb035f81b3e0da60379037bc1bf60d7b06e781bf0153c240c451d828fc137c279d05fd29d1d08480448424c810510b4a0836020d086e5139e053e053f0138416f684be04eb81798186e064518cf0401423d22d79188e85f202f8017e418ce8b7b539f22cec123485a513c5817250a920a6a10808ac78200a2d79106c906e144e8c4753baa36fd0dc086910693037bc0df8240c451f826f8137e277642f9017e418cea6b918ef277217f50b5b45ad2169135cc100516bc8a9f06dfa1b814e8a86910693016700dac06d906eb017a541c885c50427014f80828856e020d0579823d2289d0a40052202510251c09ca891a48bc0d7a823d2289d16bc8c47511002ded18ce9acf06fb22d6d1a5e04a204a38355848d4159114fc7b524e8485a513a021b988222893d0a7c05494d650c4745fd231dd2044289d16bc8c47538e09b1d148e09bf05ada36fd0dc086910693037bc1bac266d0633a31b817f485f005bda3078bc5c5cbc32d432d90ca00cea151f04514e7a010f0c35c2a3d2f3632fa19361966144ea71842f90962c5ff4289d4e22311e144e8c47537b89ba54e00a7090bbb22d6d0a420dbf45ffa1a4418dc8ede08f48a274623a291c0944094705ffa246918dc73ba08f48a275372a289d0dc2869406f58188909f05c62144e85f202d202ff90b54852104df81b810dc28d26034a037581bd6266d0c45047a4513a9b4c4dbc0b5b429101288128e0622448d245e037a4289d188e8dbf4370a1a440d280def06f58319d0c44852144410a2745af2311d4d8e8a4705ada36fd0d220def0633a31b80c1474ae16bc8bfe45ffa88800b889122144e8dbf4370a1a440d280def06f5890310a42188a0b380a274623a73cd18ce84a202d29f3686dfa1b810d220d26036b01b64a044100516bc8a56052b81c440f648f6f07b3a92d054b411e9144e8c4744fd013f81e2c87b043d2213e0183604e54311235ed1a4c37aa0d2837ae144e89ee027c07898200a11e908aa08af039c239691836062242bc237a91a4c1b6616bc8def437ca1a440d2806f403728188918342dee144e8c47427c818850c44986e434a01aa81ab40dd706ef81be44cda0c675333231b8e9542d79188e8a9f0314817c817f485c40bd3047a45af2311d18cea6520305018e018de0c16048d22ded1b8e8dce4348834bc0d900d9a06970727820b42a6e16bc8c474633a182816f686e449602349811b408db06f3061c860b8c67837a21bd90d22069603480371c1b3c105a41bb21b216cf0a2747ff01930192e3f6a0802847a420802438f88c3ffc4c60075243e2216403f3498b5163c058e1d5d074e458f87c987ff0989c1f1c8ad60f830ffe056b815a43e7437ac311428990b5c8c4642ee02ee80bbc09a7428a04c9930423d190ee48887021e0227d0cb2865a465b2326c193c0650064d019c01a0c0cde066b09698271c97c225c826054443a6038513213d074f428994c0004f44b55043c044fa19650cb48cb6464d832780ca00c9a03380341819bc0cd612d325f082f2062882b90a668513297b509e81d56144c85ae427a01454145e0e9e52f101351098485ec04ad8b6782d7212e012fe0b6745e384ca859f0abe823d2432520b4585e08f28a26443b889810904896f028604d18200211e5144c8ffe049f024fc094005160241232f9197e86604330a326c193c06500329019640ce20c9f066d896c80f7807ce52d3096ac110e0986044f2134510ec096f08130a2744df896a94b568e67079f04b9074d496992d3c1dc80e5412e40e91043c45cb0400442d0215c204c1005144e8b5e47ff01294095004a90255025581c0e0e4e039403aec0ebc0766076701da80ed8840c040f016d80b720ec652c4a291c0a425dda144c89bb0a00a57f8623a2a7c0c7217a608f48a9f02250249843dc11e9144ea567424f014780a4404a202520251c1d1e891a421701aa10d528691069301bb80d3c06b806bf8376817fca4bc0ba40bee823d2289d188e9776451d028f84a02075a4443894310d2206a806cb01bb01bde253d05ff240311bbc8ddf4378234980d280696036481b380dc40b5a52a28319d16761864448d22d1c2a1411e9153e0b4602d30150812348a96459d0536823ca2899188e8a9f0225017a817dc8629064302d690dc086e2469301a580d3806b606eb01bc017fe85e942630265d0874087b448d89468113e8659464d832f80cd806700241226180a18269e08f28a264513a24f809400516024123a3d197e84f6064f03add0ce2096e09a90c4746df81bb846820b5a45ff2321817dc8c6746ed2349837c411e9153e099f126022f9849da869106b5836fc0dd406ee11a082d6d16b48bff4a5405ce40bd2891a44930997823ca11e9144c8c474225034ec1ade0def04d7a319d10fc0449424a8127016b486e04371234980d2c06b6037804f4c17fe875842f1010f04998089e444fa216810ae093f0f89907b823ca28990cb2865a464d83278197c066c066f01209130e050209930bfe426c21bb90d2235be144e844a028f01288089226be144c8ab604dda49b823d2289d1b34a49f4771047a52540a2785af2311d17d60bea48890bcf05e724488372a61750d2804a204a39c3a823d2289d0ddc9bf6434881288128e06a81235047a45132311d1ffc248242ca816581cee0ece07b783edc1f748fbf02d5236fd0dc28691034a01a401b8e06ce08348837520b404f40ea3047a45132289d188e8ffe122a227e813f6073103af03cfc1eac07ac47af0243c48d88a470290826f8137e0efb4f88a45a922ca46a82cc055885132919517ce04f4122b0a27851322ff90ddc8ddf434881a500d200dc703670837520b404f40e990a2642ed027a83d841d310948739e144ea40742910291c094404a404a3890e12e5c1c961b34a4400d9d0b8e152d0b5e4623a17c80be00c6745bda1be50d281b960d22069406e3837bc1bbe903218ce859e02d205aa823d22899123486a84355235590d220694069781a641b3406ee037a01b941bec2426120f213d0747c100516bc844a052b0295c1034081f02190a97851323ff8482c82860b900414453f8a96853f017d05634289916bc8c4748c889031180c0c0703ab2188013d61fba188e906905ff288800be4319e144c8b5e4623a3ff847868b7605bb82edc177c0bbf02f081c701cfe07ba03ed03f3d16d423f44ebb06ce823d2289926c20bfa4377237791bbe86f04348834980d280696034801a880d5006b6036481a980dc40b5b45ad216600b4405a5048d2249c124c0492059d08f5120b404f41d4f0401451322a6d15349d73452d8107814fe04ce0777a10f03c7423c40753a1280085c1146418211e208028a2645af23ff8476c8a56052b81cd01ef48f7e08f028964fc3c37bc633c2899188e8ffe1108218a80c682388442b08ea00e82076c0c2e8415c44b2839a4730239911cf88e8c44b241120802847a422a811591c541a991a9c8694034b040b41b3c2a6a472a289e144ea3920834a5dd90a42042e41f10401423d2371d30ba8691022a811580d48047602170725851323ff84480237a473383afc0f78985d082b8896420d220dd482d013d074d48cbc39ea0401423d23ff8467684520398039d81cfc0741440b81038120e0a2645af2311d153e044a119e0501c4682869106e3888811bbc8ddf4378234980d280696034e01ad80d92069a035301b380dc4087b05ada16600c72059c11a1a296c0a6c85c804cf01ca908781e3a0f238114509401ab00e4b0a9b44ef1f228623a36fc0ddc0b5b431c8bff8da70a26851323ff830ba10570dfb0896444b60ffe106ea888020b4172e0ea90a2747ff028fc0a42177611942800c76bc100508f48a264513a3ff8459684550457039d81cfc0741440b81038090c09be04df81ca9087822e5432ca196919360c9e0677019e80a9c1b4e1181a371d0dca8691034a01a640d480d9a081687c8854d42d79188e8a9f022508b8d45a60d9a46cda1b390d220d26034a034ec1b3e0da60358035ec1b9e06e106ef81120153c056445ada89b00be005f9063782ded09cc6b1a144c851a08a30659432d2326c193c0cee033d0153845a60a96452d889b13c7486f042cc01a580dc42d6e144c902d434a01a680d4c1f22023c013d0392c2899144e985d082b86fd844b2225d106ea416844c489be04df8823d15ec5cc0228c8ae50f089fc7421e0eee851328ad909e81d42144ca2b3027a0749820021005454222a043aaa1de508780451432ca196919360c9e064d0195819dc067a02a7089b0fd8c146851341005451a8876043b810f04026877103a4220dc44c08a964220025bc14dc0450432ca11a019360656108f04004200a11e5144c8b5e4623211450cb2865a464d832781934067006770345c0cf4054e113602a5914fe0a7e020a22ded082a05e60204a2fe90880096f02f50135113ee0a1a0c510b5e452d878e9155e859802f102d6d3a5a86e045c72242851323ff9050c100110ec0877424f0a2647ff0835c20d2830a08f48d9a436721a440d2806a8037082d6d16b48b3b42050401454f836fd0dc28691034a0367c1b4c06ce054f0159141ba84243c110d26037e0c778200211e5188c8ffe0203020380868086a0435810d80900048106ff8381c1c6e071e471f8227930ba1bf6032ca196920d20c9b064f019c01a0c0d17066f019e80c50a21b05af22ff917fe85f002f30b7b85132289d137c09bf0707a1c1943b48a1a02f10269d0bd42fea0800847945132289d0b5c8c4647ff08745080c080e021a021a810d604360240012041bfe0e07071b81c791c7e07200fa187e1c4058105708348806941ba89be04df821581c1e8706444f219650cb48c9b064f019c01a0c0d17066f019e843b485e205e38179017f48b674314217a809700a1a09a50a2642d722abd099084c942e00145016ce84b809a30b5e4623a3ff841f88b7a06030301c0c080605074301d101db40f5b07bd81f780fd00b6b05b7818b00fd8937843630cb608a10a27450d89da854f82d691b7e869106cf83698153c2b1a416e196642bc853e053fa1ad82d28b5a8200a289942e22175434881a400d4406a806ad8359c0828a19905ff2377d0d280deb427d0c9a065f0102510fe120a08f48a27454f82f9c0ac00562026282d690dc086e14371234980d280696035b037580d9c06f005ffa17a542fa8a3e028e052d421842164048d211c449dc100542f00a9b420f020e84cbc1005106c0419132f0dbf037702d690ac02ffa144e8a9f04df026fc147605210b7001e7142c8869106df81ba80ddc85860d620d7e025f04ec85ad217a40ac02fea144ea14710ab82ff9137c0f0f508521208200a2a7c0ddc8ddf434881a500d200d9f06d301b38153c0564454d22a590848083708290a26484922f9c42142120109ea36790d2c06f6061f1192820021005144c844a054d22a5914b60837109121a440d320dbf05ada166039301e4743ab210c910ec08770250020fc08128c9a464d81964420011424222289a193e1026144c8a2744df814840ef4843c108782a69152c8a5b0f23a166016b68dbf434881a4020b4842e144c86ce434a04e0409e81d5a144e8856021702a690eac902342909cf6864f0cfe82d2891a821204148200211e539e8044020291f430fc3880b039ea83d61d1e9ac544cf9cf685af2835910ac20ea483482a6d15348a7e0f9d02ded0b8a2fea144c8ffe03a08415c41baa0d741850c47454f8367c1b4c0def054f080945634100516bc8a9b454d229fc14fc40ea419a2d7a144c8b5e47ff082800e821057105ea27a81fb48bae02ec8b7b8200231191ffc087604178257812b4628a0b480beb34d709ea1fb50a274230813d808e448be08028a2645af23ff8415082ca141c149a1936341a19340cbe083fa21fc808428991ffc20a215350a9f0c5ca26d9153c86b8469306d083080afe853f829f808288b7b453502a6d20b404f40ea90a27483488069137c09bf051f81484408c205b104a211484048395e144c90570c2484111411c84f40e4904004200a289940480759077d01e100ee08749421e0128008a28659432d2326c193c0c9a03360195419bc0987103682a5914b608370fefa105114ce083f03c0a102512b408b70831040145af229fc14fc102d4f9d0105116f6869405fd220d8083406be02f101710139e04c842560ef7823ca2899188c859202ca039d81dd69849021e01d4109400451432d232780cf40aae42ac2296c0bc40a964f9d0bfa8200228990b5c8c474527814a41cce0ee64c24810f01d3484a00228a1969193c067a0557a2ab90bc4059805fd22d6d0be40dbf4633a1a446f7c311d1b8e86e5434881a501b7e06f93e7905a418cf0a264513a800c4000843c100d226fc0e541849027a07488623a2ff90be005f20633a6bb10d281be608008401423ca1ca80ee21057020a220fc08128c9a464fa326c0ca006590330073d02414393c3092172e1d1d040145af27f1c3f9a0a9a454b2296c106e1ff642da1fa88200a11e9153e044a0fefa1cc0081c04860f23a166016b68dbf437021a441a4c0d3b06cf836981b8e06c9022402a7839f614da08028a2745af22a7c30ba1057020a22ded3a5a842402f802ff93cd689bf054f217a51b3e86910dd50b5e453f040b53f00069403728b7b820021005144c85ae46232177017760e7e082b861241d4c84a00228a19650cb48c9b064f032680cac067a0557a296c152c8a6e053f81051082a04094220025bc08d0211e08f48a264513a2d79188e8a9f0fc002a5914b605c5053382fe917fe85f204df828ec147e0c6746f7a1a441b6e0dbf05ada2d690b30059e42d28791d3c7409070f8883a5d09401146188e8d9a436721a440d280def03709f3c8200a11e9144e8b5e4623a2a7c0a7c0a7f0ca4040b53e74069405ff22fe91a4e069a0353035dc0d7c06c00367036b80db40de706f5828ec147e05c502e301710097c1f34454da18880b301f2205ada10510adc0dbf43702106808320578034883498139e0d9f06f7837ec0d5804e1054f0319d09281ed442d2019153b02849904eb8c378623a1bb90de08691034b037bc0dc40c6742d20b5a8623a17c80ac00c6745ad245b86f7c100108028b5e42f1017142db88a9b422007c88082884150204a3269193e8c9b0328019e419de5b560802847a42250115408ac08170477043282002100508f2847a420a22469082a091b20291012090506500cc10401423d2289916bc8c474f122104810ce086f021c82458122e070003820386c0e200718071d038ec0e420722040b0206c090807144707210f03d3e853e053f06520097c1ec40f6a02d6d16b485a40f6f8319d1bde86f9434881a500ddc06f40372841a416f68bfa42e21ad2851322d793db00b7b4372a1a5035da40b60bb0102d434a037acf50c2d79188e8dbf437121a440d2c0da606e3837bc0de00565483482ded0b480bfa42f30c6785af2311d0be40bf602fc81580205a8b5a434a036fd0dc086a106a381a981aee06c003728379c1bd60691069302ded1bde06fc0633a7a8418ee860a030703078186c04e10233013b008e423ba144c9ad3188f04004513216b916bc8c464623a79ad0bd405f002f902fd83cba8856042b821681534840946cd21b391b3c864e464fa32990d220694034b032780ca00ca706d30371c1bde06e1037b0347c0d1806850563a2ded18ce8b5b459f016f80c680c6f05b3a18a10c440a1a030a0391d0c8c31fe188e856446d32369d0d220d2606df81bb80dc806f805ada2d6920d205a4204b0b5e4623a17c00be40bf602fc878cc152c8a5b0f23a166016b68dbf437021a441a4c0dc706f781bf016f68c6745c70c77823ca28993c741cf40228a24fc09048cbe4330a326c0ca40679033c1ad0832ca196919360c9e0677019e8d684563032cc2899188e8d9a4367236790d220694034b037bc0dc206f635ab0cd64e0ca1940196c73d20802847a45af2311d3bea8a56052b814b01e7e0f6f07bb83df8103e0f674f04217c817ec0a9646cd21b390d2206940354037bc0dc2091a4633a2cec5adc11e9188e9df94348836fc16b68b5a42d2077f11a4c06a9037c104a822501a781b4e77da08940d3b06d3011202b2477c03bd80f4607cf83e6c9724311d18cc0fb707df92e4823d22d79188e9da446030181418bc063005b582dbc0c54062c0ed98408c3ab41d710ec0a77210d4a86a6469301a500d3006b0036481b8427029d7345ada2fd808c209260ee1269f40a90096a107d047a423c223bd0924116d4ec18b5b8200a2a7c089406a44352a1a441a4c0d3b06cf836980d920a9e0eb9a159108141122153e044a0218041690d248d27469301a500d3c0da7036884e0508900a9e05fb1d8e85af2311d08941d5045df02efc0bc0063205b5031583b1a8430082d21a410d248691069301bb80d3c0da705fd211200a94159208f490230ead075c43af29d8142490118416b69d73437023498364c11e9153e091a435421a441b6e0dbf02cf0b5b8513211e10d4c869406ef84d805fd41005153e697a08f49d66023c21a910d4c8691034a01aa00dc2091a459d0b5b8200a11e908c808c6020a2246914fe06a8454ba1a4415d60dbf16b7047a43482349d0d2206940352036fc0d540478480a8b5b8200a11e9188e8a9f0c24a61b909fc0485062b81a501a7c06d1036a036e80dc20dd706ef82a7816b68b5a42cf274483a5205e90e96a371d1b9c8691069781a901b340d2e023c22bac08c8697616bc906905bda17c05fd410050bb00a67054da4a1d1b348d9b4232815d808c80691069301a401b8e06b006e78105125e084b4053f8213c0b9285f90ac90a2645af211280860105a422401a411a5c86910697835e81b340dce0834873ec152c8a7e02b002ded17f485c602e201394978c2d7914ce054905bda17c02b24739d13bc5dda3872289a08f48c47459d0167012348c6746ab234bc6fb41670633c16880a7c2b1e0bc42ffe0802847a45af2311d153e1b4c0e1ba16f0180c0c0703020181418bc0c5f031801d1016d60b6f031503e7d39300b5b46dfa1b810dc28691069301a500d2006a2035401ac41afc0d9f06d301ab00d9206d9036704168153c1cad42d2872d4152e8ac7424c81118245e883b08290a26453f812f8396009df0f390a27427b014382764100508f48a27448d2463509ec0a3e0e4c87278152e853e053f811c808288461245f0401454f814d908c2083a092908c60af1047a451322a7c38908691034801aa01ace0d9f06d304168098a0a9e0e382249c09241a7d027907928513a14f814fe1c7805ff2158016b486e04370a43091a4c0694027b01b70d39c289d1bbc8ddf469301a500db8118d427b1a73823d22a7c123485a505ad21b810dc286e2469301a500d2c069c035801ad80db206dc06eb01b380de0059e4e28a7158158e8a97424c82bac917c10050a900a7f02bca119020a4289d153e0bff454da437d0bd28534051f027bcde2c11e91b340dbf037702d690b4a137805ff215801534905a49642349d1674493e0d54246a127c044208a10401451322d7932c21bec452b0295c0a580e1f073301cd01d7c079e079f83db81eee0f674dfd8705d0b4a1bf8023d22899188e86a806f78246918ce8b3b08f18b5b8334a5f7cc694289d188e8b5a46dfa1b810dc28691069301a501ace0da606f781ad80d9c04c50563a2b1918ce8a97454b221f817de08560c67210e808780ee74507899b82d2017c8320e2b1a0d220d9a23c1047a4623a1bb90de08691034b01aa01bde06e2209d0b3b18cf0401423d2289d16bc8c47454f86f250c640e7f05b50315823228f9b4c9b248b00ddc8dde46efa13d816b68b5a4348834980d2805a202d281a400d4406a8036481b700d9c1a73448d24168d30c6f050e620f4644ef1904854f8112810f604b6132f0c474db4839b824580b5b45ad26df037108694035501ad01adc0dd706ed81be4098a1b8e42ec0175820d28dc7437221a441a4c0d5f06a306e900bfc8c8617dd0401423d2289d188e8a9f031c8319d0bd2864402d302d183030891a427b028f813de049204930265d247284b6420504728623a2ff917fe90754643018e484842d791a4e06ce03728416820d20a9a454da2ff917fe85d202e28b7b823d2289d0ddc8ddf434881a500d2006a80c372416809ec09ef0db622418092412422473047a4926a24d848d4100508f498d0422a8115836be8ddf434a01a9813bc23ba36b086940372841a417fc85f202f81aec85132311d0dc206f905ada2d690b480c67431c82ffd0bb409ea0e8d0401423d210400824086f021c82458122e0e3b03910205809081b3e0e2918d316b709de0d8586be8188e990702b22159514fc05a40d9582ff90bfc85d80834a46c80dca8b5b434a018e4c2b42d79188e86ee46ef2377d0de08691069301a500d2c0d7606e3837bc0d400d7b035301b380dc4106905bda319d08f088ef45ada2a6d2dfc8c7606378167008cc91ed02e404e585132311d35f4190702b2215950a9405a405ff240b5201886ee434a01a441bd60def0d698c6785132311d0be405f00d7106bb10d2806e1037c82d6d18ce863905ffa1768d68c2d790d9c06e5083482ded17fe9acf02e282d690ac02a5a144c8c4743772377d0de08691034a01a581b8e0def06f581b8820d20c6745ada31bc0c4409ea1c8f054e155d0c4746dfa1b890d22069606f781bc018ce85e617ff04b40b930401423d26a70356c1ab00d5d21048122c0917071d81c88cff4289935668a4e07b71a9d851323afc0ecc6a7635601aad4d5198ac85132399c1cec6a76144c9aa00d5186a9931a087ba03ed1a9d851323e581ecc6a76144c8f7b03ef1a9d851323cf80f4c09bb35230a2744df026fc0a420e57038403bec1e1e078503ad03bf89724289916bc8c474d2da16f016f40c5e062f81c880e880b6b05b783e7d1e1e90920d35069d10d280ddf09bb8bfe8513a27bc09cc8d7a46bda1a441a4c06900352929984ef118d8200a11e9153e04144239048bd092404640b3d0a9f34cf0a9f02d28223c16b48dbf43488367c1b4c0a9e0acb0b3a0205029fc928414d808288a7f152f04004200a289d16bc99610d16a1294095204aa0703839381d76075e03b503b581db6075a476325dd932be8be7027c828e813de0edf426c23ad910ae085a06b7a1ae108128691069303269193e8dbf037701be01936065005ada17f91a36068c02cc19878200a289d16bc8c474d0b22efc0bc20e3b073f82db823228f9b43c2a64d90ddc84f6051d01a44318e86b106b78102812fc13620802847a4d04a209808aa045606ff8395d1cdc995f45f38215831ec11da34088867070d0387c31a0389e08f4995f442b067d433bc8916038a2100508f48a274c68221bc08700439040d99528200a2d79188e8a56052b814b01e7e0f67477f22a5d17ce0d9a43672641c0d2206940563237bc0dc20ddf02d202d6d31a617fa0800847a491602d6d16b48598059f065f01e8c0f9a07cf01e880ec40736042b8216808128c9a43272327d19360c9e0328019e41a360d1f0330033bc0d18054e0cd6861b90d2806aa0852a176020d28dc746e724b010d220d2f095d01a900d900d9a06970246922da11e208f2847a4513a13d809f209ef079721f411e349996434a01b380dca1069054da296c155c8877024121254248419624249122f851323119188e8ddf037c8661c0bfc85ea06430319d0c680628430901918142e31fe144c8c464623a17880c720c67431e018a1191c0c0f02808636823d2289d188e990442d2813d8147409ef0c68227f8090a0efb45f38638c09b484d84447065890d280ddf05ff2175820d2897e43722349835944908926c39dc1d9c62b20802847a4513a6509082204120437810e008720916071d8206c0e28870845f38638c320e04da426ca159114360a7e04bf21ac91acc8d26034a01b9020d240b613bc17760c80064d832729904473303af80f3c64c20f440762039b193085af2311d16ec0632062b04d908c8c11e9323e0f4607b381e0124580b5b45ad261b90d2806aa0852a41a5258092ba095aa4124844c100516bc8c474c822295814ae052c079f83bf917ce190702b2221f8111e18ce421e03b9d23e2869403708377c21128b5b431c85fe8623a369931b8369e309290a8436321a50c374100508f48826022a811581cfe0e574737223b917ce06a4435321a440d280dc706ef98dd8200211e5144c8402043b0227908a2893e049f8111109048658464f0cbf86b7a1ae10d220d26037701b9020d22ffa0d220d2606df81bb80df00b5b45ad217f90b48063918cf04794c280a26882b86174c5ac11e5144c9251444f224f8127e17e00cb3040145af2311d16ec0bbf02f0846450f0a86ee434881a401ade0414444704da84db215910d748d2f1b55122c082d041a416b4904442d281b390d2841d60d28377e08f48c4742ca81c641ede122c16b70451455721969193c19ea155e8aae463585e5823ca4041308e120a144e8fff03f121290753416b916ce854e05bf01700557c11e91b8e86e5434881a501aae06aa024a091a82f8029f817548bfe4b8b06e8823d2289d188e89fa04ff01d310ee4879444cba13d80d6c90a8469306c58200216b9188c887604af020bc16ce85dc05dd8aaf829324f506e3c498c864c1bb90d22371e144e89be04df87708513a1e5914363bfe0a085d5e08028a9f080622a69152c859c041b85368513a311d0dca9066434a019200c9406f918cf0b5e46b78371c136c897b16f70cd6424121940127e0877065b0451858f0415c20cc60ca144e8fff027d0386c0e600ebb03cf01e941e9c87a907ad83a5d0f4087a24793a1930163c0ad7082b8419809ec105a083490388204a21d8228c10010b5c8a8e4547a29d814be0a5e0204a2d9d194c8ca70d0b0b67452f0546823d2289d0ddc86f0434881a580d500d8e0371174c823d21aa82efe246a08f49753144f047a4513a311d18ce8def437c21be50df48df64348834980d280696069781a640d4806c406df81bb81afe0dda06f301b941ad40d56029322d6d124e091a424a81694126c0b470bcd05f702fdc16e02fd50b5e42ed02eac0f642dee16bc97e4083482ded0f2c8b9e09dd0b5e42dc01e55186c13ba09048c9b197d07be08348f8f8543015a02f585f622dc03cde144c97c2464d832f813d40b5e4be1a5ef119d48650065b05edd08f28a26470f81e781edc17b242412128010ee11462f7c2d7a16bc8ce70bc105ef00fa08f672f5b0b5e453782a390b1017b205bda2e78175604ee0b700f3a8200a11281034081f0b6f0e9b85d58b7b8200211e516bc8454073301cd916f68a6f05cf02eac09dc0745472da309c161e0afa4baa0a8e864d8ce78513a2d790b6805c205d7817f917dc9739426221410bc5c27a83e4c326c19ce2a3a144c89ea1fb70a264bc1013c8793416b91a0c0d0e05b3a12e80c2a2e6e13d4289a08a288770905047a4513a1b180dc2052644938b5b88e8232185ff426582624100516bc8ffe07ff8209c094a04a80254812a812ac0e070382839380e500ebb03af03afc0ecc0ece03b421da81dac076c476d81db80818081e02db016e42e58172e1d1f06f0429321a586c745cb4673c35bd0d708691069301b101b7e06a9029322d6d124e246a17cc1362144c8c4745ff217a817cc05f2032001d691d8c84ec044382b3c1d6e959008a109bb144d047a4623a169809380c6744d7a1be11a4c1ae20b4c319e279a32ee193c337a09e8289a193633fe144e8a9f0225056e40ec285680b7825c550a100b3b05ada1b811a4c069c035601ad82912043e024a211881d6c84f2144d06910ddd047a4b78a5c2d0d2206a806bf02469126c093a04eb96e18623a11280d320d3f0352035e81b7e0b5b463b031bc0b3804e5023316458513a311d1b1c06e209ff85268513a311d0c740639029322d6d1b1e8d2f1b8d16eb08f5047a4b14259712d6a16d405ad236fd0dc28691034a01aa00d3406a6048d25180b6fc3add13be289a0894086611df097709a3089e432ca196919360c9e0677019e80a9c156208f48c47454f82cf80c8805a603208169012348ec6435421aa514de0691069301a901b6e0dbf037a035181afe0b5b49e9013b00b3c88ee4477a3add15bc0576042b1632823d2289d0b5c89060b42226dc137c09bf051d82fd80eb48758421e0217c2d2a8b3e02d203b19110e0a6f044f21965196c8c9b0328033dc1a0c0cea055f215190bd80a5e16cf044a05ad236fd0dc28691034a01a881bf6069a035301ba40c8a886605db223bd185c0c2f08e5047a4225059b50dc086e14371237191a4c0694034b034bc0d6c0dd6034d01a980de00d8f0b3804f310920591608f4844a02489645823d2289d188e8b5a45ada191009240927029321b110d8c8691034a01a881afc06a609e908ee823d2311d08940c6746f7a1be11bec86910693034bc0d3206a406db836fc0de80d7f06f30355816b48b5b459f059110924086608f1047a454f824690b3c893602d282d1c12740ade04772275c11de8ec642bb03add0c3808560537818801dbe8c27058782a3919ce8c9b067d033fc15b42bea08f48c4742250585418ce8def46fb21a441a5e06990352036fc1aac0b5a45ada219811de8478449b10158513a57a9123615ff4371237190d2c0d2f03780363c2c0689b704df026fc1476075a43ac210f0a9a4289d188e8bfe4a5a94f6823d2289d188e8b5a45ada2cf80c880c8602490249c2be2052645ff24ff86c74289d136e09be04df81d690eb0843c2aa1047a4513a578816b485a60ac5a2469137e52a208f48a264513a2a7c08940dbf437021b850dc48691069301a500d2c06a806eb01a680d4c06f0048d21444298489b704df026fc0eb4875842f48219808780bfa442f823bd2a6885ea02f902368127e0ec6475ba1145110e5642144c8a274623a2a7c2804149e0a6f85441136e09be04df828ec0eb48758421e055b42b02958b05ad236fd0dc086e24a9a21a441a4c0696049f835f81bac06f002f482fe90bd405f2032003b1909d80acf044383add113e896e050b0196509a88c9b0ce1047a4623a2a7c0b4c0c86048d21aa10d2206ea03771535823d2311d153e0c6746f7a1be11bec86910693034bc1b7e06ea0377037681aac0b5a42f48246917f485a517dd047a4623a2a7c1236153405ad22d6d167c0b3a02490554018ce8def437c21a441a4c06a40364036680dd406ee06cb823b90a6c05e9054b22fe90b0205600a85047945132311d190c05a4076322b3c110e153c0477211e1119c0856044f2196519360cbe033201209127c494a153e06a54353234980d280dd606ef817a45fd411e5144c8c47454f836fd0dc086e24348834980d2c0d7e06f7837580de00c6742f482fe90bd405f2032003b1909d80acf044383add12dc0a16026a219c10ce28c9b064f01964197e089f449f0482823d2289d188e94a80a71841d51234869406a381a980d8006ca036601b3829ea8dbf4371237190d2206960697837bc0de00d8f0633a2ff9190e149a08f48c47454f82d6916b68b3a0249014d811dc8a9649e90160418ce854246f7a15800d2206ee17fd047a448304f7027de2d6a08f48a274623a2a7c147e051c0a54052d4123494c205ad22d6d126c05a602d282d1c23a08c67434a037bd0d4c06cc036701a4411dc854206db82a5915d6167a144c8c4746dfa1b890d22069606bf037bc0de00c6745ff2190009d8517a08f48a27454f8249c141c0b5b437021b891a4c069606eb01bc00bd22ffe188e86a846ab21a441a5e0dbf0377037d816b4906a17fd0a274623a18a428e01498451f9407851322a7c08941487459d82d6d0dc08d26034e01ab00d6c1489021f0125108c4514a144e89bf27a7047a4623a2a7c123486a84354a1a441a4c06c806cd036fc0ddc13fd436f02d6916b6859c031c814d817f48a9642b0016042d4411e9144c8a274483050fd137c0a3b051f8517416b68dbf4348835f828c009d728bd04ac09950a26446d0277c75bc2899188e8c6f02ce018e428a20b5a4370234981af604e502790eb6823d22a7c126c05a505a384ff50d220d9603760150817dc0bfa46ef2377d1a4c0694036481b38960c11e9144e8c474a03850c90c720bff437821a581b1c06e20293224e85ad411e9144e8c47454f82d6d20188dbf437021b850dc48dc64348834980d28069606978367c1b4c06d6037601a801af606d9035301bc01b1e0a9e05ffa149918dc049a049d024dc143e04e50477223bd17dc84664563a15240a7c056e15dd0c47463b018e816b6900817ff0a2642ed027a876fc31d85adc1a583784311d1a7e06a406bd036fc11dc8b5b46378167009ca119a1936066c033802618268c311d153e044a06dfa1b810dc48dc64348834980d2c0d2f06f781a700d6c0dd603780363c18ce887b2799047a4513a311d0b4c093a0633a14991bde86910d890bcf09990c47432202d180c8204ec08e50650196d0a274623a2a7c0a4c89970643817a42ff41005144c8a2745af24945136e09be04df8148411368659432d2326c193c0cbe03320331c271c8a56052b8387c1ccc079e079f83db81ede0efe4773a478108f2847a4513236690d9c8d9e434881a500d2c06a803708353816b48b5b42cc04e4411dc8458024902469092a04824281091e823d22338126c497208028b5e4623a4db4269a8c5f031802dac16de062a031604de022b20a9f035501b841bae0ddb06ef82d6916b685e926ed0a2642ed1192823d22fe917dc85a502b002469167412c808118a9a85af2311d177c0bbf0318818c818ac136105fd2377d26ba069421930a2642ed027a87eb412e05b3c11e90ddc8ddf437821a440d280696034801a980d9c06e2082d011e116b48b5b449b1168823d2311d153e12e44246013f8090a090f062b818b826089263434a036e81b7c06e106eb8377c16b48b5b42cf24c9026620478435221a441b8e1069266112f2144d0b5e454f811e1250e8d4e453381a580bd20b7b46cf02fe90ba42a6a144c905a4218811d00d208695469721a440d2c0d2f06af835e81b3406d806d78373820d2130e453382ba812d609ce25e30b5e454b216040b50856e02b0029f80af28bfa42e20b7b851322a7c219292c0034a041a41b7406e106eb8377c16b6859e4978241690d2086910352023b908ca04f21e2d0b5e454f823bd1a9c869606cf02a6d15348a6702f482ded0ba42fea08f48b5e4623a4ad5091012ba0864a1a500dc20ddb06ef81be416b48b5b42d28169818ce859c031c84b0020d20bfa45f7217480b6812c8054d24a14477c2a7c20b48431034821a440d900d9a029b0a9686e3a37390d220d2f0352034b8854c11e924c68936034a01b845ad411e9188e92834931a1a500d5406e106eb8377c0df20b5a45ada165812348492059d8319d0b480b46064304a6120d28dc746e721a441a5e06a406970416823c4100516bc8a9f05fd217a50b6805c50943a4169084a0690434921a441a4c0d9a06cb8150854b411e115368d4e434b0d9e823d22d79188e8a9f0864a1a500d5406e106eb8377c0df20b5a45ada165812348492059d823b918ce86a446a7232180d22069603480371c1b3c105a083482a6d17f485c50bd30401469381a980d9c06e5082d041a48a9c11e508f48a26435501b8412348b5a448d82cf80904850c125f09de24310536152f091a434a06aa8200a349c0d4206ce0372848bd20b41069054da2bac1076119a08028d47036701b9420d20a9a4215016042394213c4db448bd0d2810754834a371d1b9c8691069781a901a5c48b61a4e06a6082d047685af236fd0dc286e2434881a500d2c069006e381b380de0105a08c8841a417fc8bff454da2a690ba405c523650401423d22899144e8b5e4623a472d14ac0a57070f839980f3c0f3f07b703dbc1eee0f7e04dd8226d0cb2865a464d83278197c0cc708f6047c50d2806aa036301b840df2091a45ad22d6d167609270633a1910293447845134289d0a4c84e4427484e2823ca2899092a048248f2a236813be1e56144c91dd4370a1a500d9c0a9642ed027a83e0411e9144c8b5a45ada24e80b4c059808e821a500d4c08ee422c028bc48f4289d188e86c6037c846cc293411e9144e8c4748ae217680bac05d808d42243c091011aa08d902d6916b68936049d016982192869403630377c0df2052648c8831d8633c2d791b7e86e2434881a581b8e06f008c88b7b88c90a26820a8409823d22899144e8c4748c6a1a500d5406c603708377c0df210a805ad22d6d0b2c091a459d8249c0a4c864408c88319d13d41fba16bc8c4745df02efc2ff411e916bc8c47469381a980d9406ce03728432520b4047848b6845dc16f68bbe05df818c40c6405fe448d21bb90d221aa208f48c47462f818c00c541168048d22d6d0d5086911b7f0401454f8231808c2053622bb0401423d22a7c0924091a435421a441b6e059e457581190229e2a5e0802910c08a721a501a4e06a603670432520b40a9b454d211e11076042a08290479423d22899144e8b5e4623a2a7c0d5406c603708375c1bbe10a805ad22d6d17fc8bff42cb02cf80b300bbf02f5017880c721075448d21c801d0c0f5b03ef01fa016d6091b0493812480bd289bb0293213181136850a032ca196919360c9e065f019900cd80670067b819e8090489860497a269c119c10a5447722b3c1a9c8abe42ad21a5814dc0a5b06cf0a968200211e508f48a2745af2311d121e0488024a8437c16b48b5b449b024e80b4c10c9434a01b181bbe06f9029322ff918ec0bbf08482319d159e0720074303d6c1ef607de0227219650cb48c9b064f03268197c0cf70663819e8090490c8086d84098370a43090d28046c21930400423d2289d126c093a0864a1a500d8c06e106ef8149916b68bff44ff816600bc4091e4417055a869390aa841f8430816b485a507cfa2b3c85b410051b7e86e1434881a500d2006a603670416808288478441d8a9b823d22cf8126c053c055f217a817fc86ee46efa1a440d280690035304168477c11e9144e9094188f047a4513a2d79188e86c603708377c0df20b5b45ff22ffd0c720bbf0643042402124107544fd027ec29343c3d17ce3e7e08f48c474487816941f3e319e196c865019d5047a4513a311d0d5406c6037c8246918ce8a0e02880526820023ff81dae07bc08130400425283afc204c10011d1c0e9a0813047a4623a1aa80dc20ddf037c8246916b48b5b45ff22cec190c319e16bc85d602ec0b7b823d24170623c11e916bc8c47427d01e940f520f5b05bda371d20a61b960802843002188414823d2311d0d208d27434881a501b7e06aa037c82d6916b685a402d28319d1676246a08008fff076781ee0204c100516bc8a9a454da29f814fe102d434a0349c0dca041445350b7b8200a408c15348a9b453f840b50d280d27035301051107611e2188e86e106ef81be416b48b5b42d20158018ce863917f5047a46cd21b391b3c8691034a01a580d5006e106a702d6916b6847842d28124848d412090812866043280c9f823ca3ff81eae07dc09050a27432602ff916b686f0434b06e28200211e519340cbe0204a3cec1ed6120a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20103 24198 == neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20103 24198 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 43, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩, ⟨(sz.scCapC 14 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84)) (b8 : f 8 = true) (b20 : f 20 = true) (b28 : f 28 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 57, 77, 87, 104, 168] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b28 b38 b43 b52 b84
