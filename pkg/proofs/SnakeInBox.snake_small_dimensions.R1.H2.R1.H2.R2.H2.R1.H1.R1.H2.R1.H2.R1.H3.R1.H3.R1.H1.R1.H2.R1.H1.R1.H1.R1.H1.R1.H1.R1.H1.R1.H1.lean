import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 13087318147) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110511187370117)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 8247209713667))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059465)) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59926403964941) (leaf 59927477723173)))) (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 130304007577765) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 48933166964805)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724033677)) (.fork (leaf 130306155323533) (.fork (leaf 1695823) (leaf 61029271330891)))) (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 114912858267791) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594038632592)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 48933972369477) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 134705007206549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 52232775720983) (.fork (leaf 48934106488855) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426767385) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969932960)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393785) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4325719))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4456943))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 16643981323)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 11543085075)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 942115) (leaf 1990691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 11677687854)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d198688825226a3308010f84829743ffe24c91d648fb2462a20ab10f5887e5c3eee09f7068785c3c3e1e1e0105448e3a47cd221e90f3a85cd457d20c910f218350c7bd12be9852e8250c16863de985ee8596c12b6088b0f458576c117624e890f4c2974117a09f505ea832442bd61deb05a18222c1516173b0eed893a67c422d209c74c5e2c3f16088b05458596c2e7608ab0eed8f88450612b6984ad87a2c117523698444820543ba608070b838245c4091296997c48205262d3091704dd8599a7cd308150fd687a3c2c4a2bc90aed8776c17b6088b054587a2c3d560bab0f0d8266c18b6165b0fad85cec3f160b1b042d85d6c19561f751b9487ed463520b1114d4c2934181d31a9852e832443bb20ad511a882f7479522d21058982e642df93ca98ff2829742ba61fff05e9832743d5a0cfd06bc8285413b13729840a829742ba61fff0491879d42e6a0bdd059e82934181e0b110efa833dc2fda0bb30ad9826f410320919057b879c42f4a1de304c282d1c3e8e09bb0bdd8561c108e15e70fec82b0c2f713bc98ad9826ca57931fe51f1085a8c11460a0b044a879e45a42173b18e4c222c43931f2b04ec4fb2614ba15d30f858f32478a13ac9852e8574c3d963d911e64c222c3b060b8313c04932610020a5d0ae987ffc3c660c8f06ae85f4c19fe3e490f088584412823b910f658222c3e5608db0aed87d0c402208a29f24c9e241a2236498526876fa4c93165d0ade87ef413a532498472835e244930beb0bf58222c151615db0f2d87cec60933e211a6848126169209b317c4c57c417ca0ba893c4c200468021f0895c4c7c243fca0a5d0ae98592c3c96094b06a582d2c11160a8b0f458262c3b161f0b0f6587f2c3d560bab0f0d8596c2e760b8b0be5876ac1636085b066d832ac13d61fdb1f108ff44506215dd0f19824dc191e082f0b2f827fc1aba17d31058825242e920a691c04828543c2a0aa30b3c82764681308010bd08d502701308011c58856043f021661050885eb43e121fe51ed88290c7de215a5058a827243e860aa30b6a87f0c43e31f7505fa4fbc63e12081517588e1c419ea17430eec87abc5ce21f510fba82fd43f5a0ac905ff823042c4a08190f0c857bc2f4a1e710ef182614168e1f4704dd85eec2b0e177b042387f643f2217b89738c7c243fca2e8105bc87f0c1a461f750f4a82fd4159208d904604e1c610021fff05f687d0c2b920b4112408cec415460c790f6c4cec63fca08950aec4f6c63fca16a3045182c54112a1fc30fba8bac465613eb18f3c827625d6308010fff85b542e820bed0ae44cac610021fff0bfa82fb42b920b410aec4e2c612a217a118e84c2c62dea17749058c20043e121fe50434832243eca0b511698828042f4227d09698c20042b021661040087f9448621e7506a087d042daa15d90f6c82254122a16a3055187d0c18f224809218c5cb41a5a16a89418c200414ba2c611a684ff4610020c810b1b8d3424fa308010f8487f942ba609490fb282d446aa215811a68878cc63a33ad10b51876643db20979061c8776275a31fe5044a8cb463b3209d89168c76ec2e8d3cd184dd87aec2f0134d1852e8574c7ea20b8311a88a48411653f518ff2829742ba608a305518760c66a30a0b045948d4614ba15d305c18b2426aa30801052e87ba413d2097898a8c20043e121fe51dc88560412a217a10f188ad8414d209489e28c7f9414ba15d30f8585a2c2b16088b0f458762c2bb608bb05ad8ea4277231f090b308f58456c209489ec8c7f9414ba15d30f658572c3b96088b0f458762c2bb6095b065d8ea467c4208b305058a48415462c918ee182f7269230801052e87fac10360c1b0b0d8222c15161e8b0ec587c2c3d96165b0b9d87e2c19b6094b05ed85aac7c4225610b0087804120216611eb08ad844ec231e11df085a8c15460cbd1008490463e121f9f053f8252260231fad05bf480463fca15d90f6c87c543cf21e309df0c20043fca08950b4a8f786126209410aec4d7861112081506b485da4169131e18f8487f9414ba15d319708252418fe1fd312704cb863fca0a5d0ae985e7c106624e185ee8770c11460aa30b4a824c42c221e110fa149d863e1231a10ae94ad863fca086905a8878c27ac31fe505348284412612561840087f9414ba38a1193085a042e1e0c8f169082f74141624a09930c200414ba38611630c5ba43dd224618fb087b6270c308010f8487f9414ba15d31f508560412a217a10f18821a414d216950b5182a8c2b061dc305ee8c68612660d3304a44fa8610021f090ff28297417c217e1041b858dc2c620bdd0b4a892863b860aa29c50c7c2414ba15d304ae835742eba2921169088c8414921649045948c86100226210ac04b4863e1215d3042483124116529218ff28282c2c8616a29f10c7f94181617c30551498863fca09510bd0828c43c620a690b4a85a8c12861e4306484a08610021e5b05ad82a2c3b16159b0ac58a5042b012bc18ff2829742cc2161111608f50417ba165b04458592c2b5615db0518824c42d2a0d150551829e4490122c18ff2829743fd60c1b044587a2c2cb6094b05ed82f74126209430b4a85a8a76830b090b8482fc4468316710bc04f5062cc215d506ba4d5062cc2158092a0c576c7283088b04cd4a50610021f3504568308412e92e4185458776a6c830bdd1320c560416b61d8b0ac54c9063c861df49120c26ec2f761ebb05fd891062f020bf105844a10618020bbb05fd85e043be20b089bc0c26ec3d7527818aed8228a77031fe505e285c0c2bb123818ff282694198a1e949ac0c300417760bfb058485c243be23e81853885e025d031fe504fc825e24d031fe5047285f0c2ef132818ff282d0c3b4a0cb89640c2d2415a217809240c7f942bf20b389440c23b42b3e0a7f04bf8b8025e030889040a8774c140e0b070fe382c5c5c0209550af287794169209b30f48821c42c3a0a289700c205460021dd29300c300417760d470fa385e043c0a0a710b424d0062b0209490b4587a2c2b953001848582c2c1365) (ReplayFast.packedGroup 6 0xb5e949ac7f443c461e8c909ac32ac48720930971ac20543ba60923043885c242bf61dfb05fd85fec3ff609bb0edd85eec10f60a7b048b85a5c16f60d070ba38279c192e1fc70b738785c12aa2ad5176a826cc3d261ed30f2682a0a5dab1ee30b0e835cc2d720984956ac774c1246172f1faa87a4c13661ee30b0e835cc14520a0d0b614fd563ba609230b6987b4c14c61ee30501826cc16e63155051482cc410a20b4d05414c5563fca15d30ef68287410ba1f5f0ff985d0c3d8608a30aed8776c11160a8b0b9d82aec714a2b5904594fe56742a0c1d13ca4de564fb21ed293cacfe9418021dd3194a8305c142e161704dd876ec2f761ebb048b8341c2e8e1e670bc08317412e238e505144ca563c9a2c950ef185b4a592b165d04918564c722a0d3d0f718359c13a609bb057382a0a4e2b0a8b0ed54ec5613b208b31dbc87caa462b088b1e8ac592c12612d15928287b2a6a2b09bb0b3388392722b165d0ee987a4c2b263e1584d9834f4162e17bb0bb34e8562cba17dd041e8578c702a16d30f498999457c9381586008305c142e09bb0edd87aec2e8e178104b88b99257cb0c010b2e8774c13a626490bde8ab942f02097104c282d1c3e8e09bb0bdd8245c152e23849572c774c3d760bbb04dd85eec112e0b1711c24e3962b8209850f718fb6241cb0a9d062e4fd96149a1f4e97b2c29742e860b1104988592c1696088b0ec58596c2e761fdb1c528328c2d460d7d1f32c340c17b92e658b4c826126ccb38a50b51499962cba1dd30b0e826cc122e0b1704dd85eec168e0c170bb3834f42bc623a49fd2c21c42e1222a513d2c8b443bf53ba585d585cec4d0208b291d2c30041112165d0ee9858742f9209850b4c85ef42f020ad305dd87a4c2f760b1704d94ca96684a0a289152c30042cba1de90ff485a12494b0bbd0be04e2963fca15d306058cd42414b088b0b5d4fc962da616450f424dc96166a15809392c5aa411161fca9592c5a74136533258ba185a8a464b15f304d94f4962b9209489692c34ec11a535258600822243d7608070bc082a4416913e258f5d826ec168d36258bac876d42b413a2584448281c110e2dd905a44f09612aa09e504d94d0962c3a09b29212c27c416913825928285a8a504b1e690f4a4c0963e1221c50ff24ff1618020889048b82c5c3e2e09bb0bdd829ec2bf60bbb0f0385e0416920a7104f883422438b0a690434825225d8b169f0b1f87edc109a31509562c57ec658b09bb046348b1610023ff905bc4b31614ba15d30ec182e0c3e4528c59c0285602618b1e4d054f48316183a0b489fa2c222c3fd52f4599ec85a8a6e8b1e13046987cb472821e3a99a2c2224102a1dd30f7282794169209b30f03829ec3e2d214585a1822ca7c8b0cb90f918d9165c821daa9322c78842b013a4584598350c17a93245844582a2c2e760abb0439822ca488b3045040a4e116640a1e089422c7a2c6709304585a385d1c13761dbb04038245c2f8e35e111fc4ce16195615d891c2c35cc13653d8585098234a5b0b08011f64856024b0b1e4d06af4e6161a9a1d9694c2c5814168931859dbc822ca430b08070503826ec2f7617a70ed38dce2550b1d8b0fed4ca163ffe1fbf1e42c79343c7d2c858fff82b5c119a17d69c42c353410ed288586a6826da610b178d0f218fc161aea23d90b514dc162f1a0d7519208206c660b0a8b058d48c162ba617c311a88ada41165250584458576a720b08010ba0835043c12223904984b81614ba0abd045e8e81619a62a05971c85a8a640b16cb04c582aac2bb12c058add876ec3df52405844587caa700b0d190aec4a01610020d210b90825e27ff3092106bc4bfe61a4208d09bfcc222c3d5527f985a48255459b2080699fcc258c116523f99700825527bf3161b0ec585aac2bb125f985ea859d273f3088b0f9585b6263f315d30f8585a2c11161e8b0f1d8e3e411762478997cc222c3e1522f984598304c3de52cf98b9487a5269f315810bb88252271f30a5d0aed878ec3e460b7d04694bde611a608b30f1d8ede61116173a95bcc574c2bb60bdb044587a2c2e760d3b04598304c11a53179846985dcc11653e7984598762c19753679866987cf417b93a798fe187634154532798f098234a44f31f090ff2831a43f520948923cc234c19a60c13183cc76cc1165207984008218412c215809bdcc598c116527b98f458596c2e760bdb182448ee62cba087d195c4b6e62d96098b050d496e6187e0b7f069b82ffc185e1e5f0aff87a3c197e0b77105c835ba65730a7d06b948ae62d320a990f324b2e61002168b06558e2e665a21580945cc35643e8930b98efc87f924173084d139c4fce62cb60bdc979cc7c0c4e7137398b66820b24e733d911e288c5446673164b05a58222c3b16165b0b9d87f6c6091293984a58f76412e9213985ee8f8e61116165a971cc87641a7536398f318334a4c731fe50b3485d84109a1e30911cc90e415953c398aec82aac13160b3a921cc7a2c129538398445878ea50731e3b181cc222c12d520398661835ca7fb31e8b17ecc32ac13b137d98bdd82fea4fb3165d04fe87bf43fe533d984ba88f6617b63dd98f458306a5bb3159d05d44d76617ba1e430b514e7662bb229d98b518c766195621d98f4582f6a7db3099d04d94bb662f7636d98fe3825524db309751d6cc27642c361d8b0b5548b663bca09b29e6cc5fcc13652cd984dd82f1a69b317bb0f33493663b3a09b29c6cc59742ece1617069e8fd662da609fd04e94dd6619f2178704dd8311a56b31da504394cd6615aa17f491acc20043e120be10bf0828c24ab30801052e87ffc12621e310ef08304412a21f510bd68d4642dd21ee90bbb87b3c2b9e17cf0bae8b6646132088b0b9d8ae6417b61e8b065587b6257331fe50ae98f88466a216a296ccc7c242ba63299048882d0c12921ecb0ee58222c3b1615db065d8f884116532999a4c82f6c3d160cab12304d2667c4220991c4cc350c51330a4d0ba74c2663e561ed8904cc7c242ba608b30b9d832ec11161d8b046d8772c3e86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8f05a28f97410260b7317bc4b90e3fca15d306898d6743c76088b04b585cec6ada1f849a21c300411120b711f01886f4169208070503826ec2f7615fb05dd8b00a67070c0104448ea0c16e23e0310de82d24100e0a0704dd85eec2bf60bbb1f4085c2275070889040a8774c161215fb05fd826ec2f7608070b838245c3f8e0b490b148579412aa17a504328263c13660b730ece82ea43da21f3712de8dcf42d4521038bdd8281a7c071fe50ef88980a6c070c710b844980e3f1e16c505b8877c47d79220385dd82fec58073e9d0bc04d00e12c63dfd1ffe8334a50071df10bc04c00e19a608851ffec24ec5ffb0a8b0b354dff618021ea10b5087be257fb158f04c68a7f247fb088b05354f7f63fca15c504b1826942e0939fd937e822ca53fb337d1bde8abf417b61e8b06558c1f24dfb1fe50be18c92255fb15d30b518f8846e7a207d04458592c713208b3104c832ec3b161dcb1812824c43c9a1f6106a74cdf63e121fe5064487d946f7a1fe50ae982d4410d2097905d585eac11160a8b0bc58592c2bb61f3b0b1885a8c7c4208b305a18350c1921307d961e85b6240fb15d30b9d8e264116537bd86a687cda4f7b0b090b8487bc4468133bd860082c242e121ef11f404d6f63b523abc92dec2054154a17a51f1e8263a437b09f11f5ec7e3c6b3a0d13141c83112757b0889040a8774c13520be50584857ec17f609bb0bdd8245c3cce3f3d84d98bcf6103a0c5c9b9ec7c243fca15d305a1822cc2e760cbb04458762c2b561dcb04a4824442b4a0b389f1ec7c242bb61ddb044582a2c3d961dab04a48244449012c3d85e287f92687b1e8b05098b492707b0b7d05ee4a0f610021e3b069d82cec11161e8b04c58be7277bb08010aed82f6c3fb6088b0f458762c3e161ecb060d82d2c573921dd84598ada417b92edd8ae98576c17b6088b0f4585cec1a76363904594b37612421e309a6ec576c17b6088b0f4587c2c1836215c9faecc0943c612f5d852e87c2c2b16088b0ec587fac2bb60b5b0b3a85a8c117a0bdc9caec27c41751295d8f78857441751215d9a048d0327cbb165d04f882d14128a1ffd04294a9763c760d3b059d8222c3d16098b0f858596c2e760bdb050d8d02442192f9d8f8587b2c12960a1b15cec5604681230251ecec25d41a421e309acec7f942d8a0d1304694a6763f5a17b698cec259c14f608269f4ec59c42e112e9d934e830026d3b0c7d056149a7613820bc10adc4aa7610020d61146648a76102a1f3704028263a693b08d30f1d8222c3f56096b060287e127e3b0801052e8355416aa0d5f0fb08f332663b2e4d0bc248c76102a09b70402824ba6a3b1f090ff28574c124a1e5f0b0587a527c3b3ec91d648c094783a2fad04ec8222c4f720caa9e0ec200417420a610ac049076761a3f0c9c0ec7f941622174315f682864759a15d90b4a8a76277db21d90b514afb610021fe51b76824c42d2a16a30aed8abb417b529ed840087c243e161ecb1776cc6d42b0136ed84008592c12962aed844587a2c3e160cab17c64b3b62c96094b044587a2c2cb60cab1f868eb345edb30cd04ec4ddb614ba3f0d0aec886d4154609d91eb6c32f45adb1f7d05ee4d5b62eca08b292b6c7c0c3ce9396d8f658572c11161e8b0f958256c7e1a15d89336c2d0c2e713a6d8400856044f12278d0f854f1b663921f0a9636c570c17b9346d8f208302248db08010f848f584199215810fb8830225f5b0801052e8592c3e560931056c827641282173d0b1587cac19320ad894d6c24c41222387490d6c22ec71493ead8b258352c1116098b0b9d827ac714a1e949156c208c2c861f229656c5b243d2934ad85ee822f43ce938ad8fbe82a8a515b174905a44c2b614ba1f0b0b458562c11161e8b0ec587cac2bb608bb05ad85764714a252d85ee832f42d45292d840082974505a09310f08856044c5b1f0b0b458562c11161e8b0ec58576c11760b5b1c528d762505b0a5d0b25886d411161e431f9c4df3610020a5d0ae985b743b060b8304518576c17b61fdb044587a2c3b161f0b065582d2c6d9b3de10ac049b36170608a29d66c28642c2221350aec48b363ece0d3c9e66c7c0c109a3ad90f3a493362ee608449c66c2a2c1ad528cd863085602619b0801052e85e643f3215810f858562c11161d8b0f9582d6c7e1a3f8c9aa6c2054629a0cb70bfc82ada629b08150ffc820142c5d2e4d84b5835ac11160a8b0f958796c7e1a09d89e26c2764480a344d8fd5825ac180a17849426c20543b6e1ff90bd74fe365d1a15d897c6c56042f3209d893c6c222c12223d1495c6c5c842b01338d8ac98a2e2471b0801052e85ba413d22db504c74e63611060c83069e4c6362bc60d3c90c6c7db414e217089746c586417b9368d8f658572c11161e8b0f9585a2c791b09d91646c200414ba0b9919688a31417b9308d8ac9834f2411b094305ee4fc3614ba1e031f324dc363b16270d85ad82f72761b1d8b05ad4ac362ba6165b04ad8222c3d1615db045d8f884428a2b989886c28642b01210d852e8ced4714a0d7504ba85a8c117a2bb49906c7cd42b01220d85458566c19592c0d8f9e85a8a681b080106ba825d45f6a09d50f9a899027feb08010f8487f942cd23cf504458592c2e960ccb0ff5898e412620d7504ba834841a82158113c48562c16521d8b050482d6c5f6a17b09e7ac7c2414ba1f0b0f658596c2e7609491c528a5d412960b4b10da87a2c3b160c1b0fed835d412ea0aa312bac22f472eb177d05ee4a5d610021f09131c824c43ca20b290ac0835043c820d7516dc8282278eb09d50ac04b1d64e72273519da491d6149a163e9c3ac78c412622b6104a8858444f112fb5852e835d412ea1ed515dac5cd417b933b5852e8240c2c060bdc96dac5d0c162209310f9c89c543c9531b58f2882522436b164b05a58222c3b16173b0fed8d992556b098d185c830042cba3f95044f82b7c17be083f05c087f74187a2e34979ac29343ebd37358ba8878c24e6b165b04ad82d6c11161e8b0ec58592c2b96158b18a84e4d63c9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa30aed8222c3e16171b0ac0820842e19379b8f0985bf24f370b7d05564ee6e180208150b2e85c242bf61dfb05fd826ec3b7617bb0f5d8359c2cf616c70fe385e041a7a0955115c85f024537372b04594f26e106220b918f54d26e14ba0d7512ba825d251370a5d0b25857ac3fd6093106ba822f413ea0bd4958dc20041aea361b06a088c542cb5351b85ee8270c1165391b852e835d412ea0bd50bbe884e42bd5361b8400829741aea09751ea08350417ba09310bbe8906e16962a8505514a06e14ba15d3141e8ef7419a616a30551876cc3e7a279299f5c78ec1a763deb844587a2c2cb6173b05ed8a7ae78660aa298f5c22243fca08150b2e835b44d66236b049e85ffc12de160b187582d242bca390b04f88cdaa61d708070503826ec2f7615fb0b84859c45082336b928582c7a46d70c010444820542cba1dd31085879c42ce2342b04ca887cc1692080706038281c3c0e09bb0edd85eec14f615fb0b3382b9c112e0a4706538339c3fce0bbb0bb387c5c16123b4b0ef285b944a56178105f887a842d4209a1062988aac18ba081d04d987e0c10861e8c9155c59743ba60923042e8323415f20c4304d98b4ac7e570d3d0f418300a6e570a5d0b9d822ec11161e8b0aed8256c6bb12d2b85f188ee44309252b840087f94145e178f04278582c2b8a1f611d718576413b21e190fcc85e64615a15809a15c3004111208150b2e8b52c1692080706038281c2c0e1e0704dd876ec2f76087b053d857ec178e0a4705dd82e1c3e2e0b0904aa8ed2c79960be90bf4833e42d1a08f89e65c3004102a165d0ee985e046ffa1ea10b5087e0c11f217d905328d28a76971fe512dc8763c2c16284118254b52e3fca3b8b12dc8763c2c162dd30bdd8221c50960b090afd826ec3c8e08c70bf38581440961d9d0f4e8f9746095284b84f88c12e4a161dae9025c300416120ba90afd8774479a13b8b95858b74c2f7616470b9382a9c3cce0b1704cb8e6cc63170c010444859743ba6159d062e87fb4103a390b047a826cc13e21ef10f54857c42c4617810f4687fcc2b7617fd0529876ec3fcd2b0b8ff2828bc2c16390b04f88213c4a172a5d1ace4e42e16120bfb0bdd8b08a42170c010444859742e1215fb0efd82fec13761dbb0bdd87aec100e170706238349c114e09a706338359c2fce09170b4b87e9c3f8e1e6705a4887cc75e60be90bf48763c2fa208f890f9c2224102a1da91d5e857942cdd3af3860087f94102a1dd304aa8dacc12e61fed042e8e6cc136608f51bd9896e42c163e730af88a5a4111a1dd10ed685e0410261f930fc0876bc507a21738b628234a7ce70c010b2e85b3454ba359d0ed7827c4744a168d0ee887fcc2f0208130bc982d4c1a7a0a63051a858b26f67165d0be88b08c2c4623690f4687be413e21ff304018294a7367165d0ee987e0c1886166f0be885be26d67159d062e49ace183a0c710b84857ec3bf60bfb04dd876ec2f7609a706838289c3f4e0be70f3388ccc2cba1dd30bd18218c145923339699883942d992d33860085974145a0c2d053e8d8cc14521dc10606858d26c6708150ee9859cc3f4a1fe29919c2f7413860aa29e19c29742ba60bc30ae1822cc52420bdc9819c7e6417b9203385c287a527fa7165d1ce98774a6fa7165d0ee98274c2da609fd0fd1857cc2ca52dd3860082eec17f627bc9ce9c5e8c3f4616d298e9c774c152609f30fac87be26da738a51369c8b4c11653ad38b2985b4a55a734d905fd4cb4e2c4a08149169c350c2d453cd38f5d8201c590134d3840a822bc2f4a08ee9469c355416aa16749069c29742e862aa30b5185af4427215da95a9c9e4c154533538ff2829742ba609a30ad182ffc3ea6160b15024c54e3fca160b176e85a8a5ca708010f84832e42e720be105ec4c94e2cba1dfd0fac4f14e3b7615ba9629c222c3d16165b05ed85a8c15461e4316364fe4e6072084497c9c20542cca376293c9c29742ba63193045985cec1176088b0f45878ec12b6383d04694c64e14ba15d304e185dcc17ba3d1304694ea4e553a09190aec4ca4e3c3215809149c776473453c938ff28574c1756173b045985f0c11ca0b789049c20043e120cb10b5887c124e270d6704dd82b9a56271fe50ae28234a46273ba50ae94f44e7072165a9689c200414ba1f0b0f5582eac2cb60bdd044c85c642b0226138eec88b1274271f090ae987ffc1a4a1e8905c4879a46a3924138f848574c164a0a049809c7c243fca1fff064e834a415521e949df1c7c243fca1e29167c48f8e144215809ef1c301410892de384b58e78c2c2608449cf1c29742ba6165b0b9d8bd8a7dc70b6318014bb8e161a08229b71c7f943bf216d89d71c574c3e560aab04458262c2e760b3b06698fd8c11a528e38ee98245c2d2e24a29fb1c258c5d852f639bdc82f726ec7161d06b949d8e2ba615db0f1d8334c11a60a630bb9835cc14861f229cb1c20543ba61fc7058b8c88c12a92e6386a382b1c2c0a0d449d31c26ec178e09549931c26cc17ca09549e31c574c3d961dcb04458762c2bb61e3b065d8c5e415452fa39a118574a6f4715d3047982bcc11a62e39055148e8e12ca1e949ed1ce7e43d952da384f587a526b4708a905798dcf2734715d305d585cec73f921a38b9d822ca7d470d3b06694ba8e2e862aa29b51c5cec4d47250505514ea8e47fa173a9551c5a8c6c8a17389151c2b943d293ca384458592c3c6134a38b11826ca49471ff304d94e28e3fca15d3114e85b643e5608ab044582a2c1756173b0ed589bf411661da513364d48e102a1dd30afd82fec137617bb0b838245c3f8e0ba904aa8767464470a6504d94888e57fa0d6d1e614b08e2fa23a249a11c576c3c7616a30ed98334a604715db0b514808e6172098d0b6c8df0e2ba61f2b065582aac11161e8b04c585cec17b60b3b05518a70e2d460cd3046985dcc60f12ec38b09822ca6d870889040a8774c1852166515928317279870889040a8b0f467060b8f1a018d10c161215fb04dd8201c3c8e08c70bf382d242c0a15e50ae9824b45c86) (ReplayFast.packedGroup 6 0x16a30aed8776c11160a8b04cd85cec2cd6274e9ba7c5df44f35274f8ff28574c3eda173504568e23c155a318f0b8e822cc102616f71dc782bdc134a324f0b698298c3d8a1f049927c2224182e16170f0b826ec2f760a7b04038799c3ff60c5d0584830744849278f84098ee3e3bc61e710b6985c243c2e0a7b0ffd4d63e3b5a0b0906338a63e137615fa98c7c224c1559218f8ff285d842cd20a089b47cd36418b9268f8ae98bfdc611e0aa30aed8222c1336173b04598e23e1626288f8b9a82ab2611f0a5d0ae98270c2efa0b7d045987cec1516159b055648c3e14ba15d316fb8c43c587a2b77151d4a43e2efa0aac9887c29742ba60bdd0b2d8796c12b6088b054587a2c2bb61e3b0acd822ec154622971bfb82d4c2ee608b317fbc350c535137f78ae9876cc12a62bf784598cfde19e60cac91fbcce9c17a63f3696fbc29742d4615db05ed8222c3d16165b069d82f74587a3278937bcfddc674e3d850ae9878ec1a76088b0f458266c17b60aa3067985dcc19593f77852e8574c3cba2a3b113b8adde1a861db30bd98334c12760d3b059d82a2c3d16098b0ef587a6c17b60a1b0ee682a8c17aa177d0b3a489de6c7616a29e3bc22243fca0815052e8774c4fae1f2504528329416ae085f04af825542c1617c70edd87e1c587a39b70f2e8bcda736f15d319d382f4c7e6e22b70b518a81c17b62cbb0f458358c7d4522b7852188bec3c8609430f4f834bc17723f170ac8856da7e6f383b052e4bcde2ba62c3d18fc8a8ec17a62fa3044587b2c686e0a4306a1876cc16861e9f0669834bc16760bb904c585644143615b718128d0245636281a9a1bc29742d46315305ed87a2c1a7608d3047e8b2ec5e8927d7840087c243fca0a5d14cb82f842fc20811041b858041a6e160b18ab8797456ae16a30eed82f6c15161e8b0ef582c6c18360d3b05e2829742ba62a3b04698334c176608fd0f3187fd44bf12b579aab87d84478e3827120d828c26aaf1d97161e8a8ec1a863b9698abc7f9414ba3c5711cb88bec436a3f0511ac82b54772e1d969e2bc7f947f2e16a305ed87a2c1a760bc51ec28ce9a7f2f1f610ecb8ae5c4f2f1e431dcbc7d343dad2b978ff28ce5e14ba239785ee8596c111615db055182f14452d29978ff28a69c17be0a3f0b058c39c5bce25171c738f25c5539229797d189e4a792f0a5d0f8585a2c2b16088b0f458762c3c763d169f8bc2974681216610b458562c507a1e8b0ec58f45e11760b5b172d82f724a2f0a5d0ae98a81c478e22fb05ee8596c3cb6095b044582a2c3d16164b0af587fac2bb6083b0f1d87b6c2b960d7505518871c51f60d4d05e98350c176e08231dc882f525bcf0a5d0f2e8879c540e23c710e38989a43cf38e7154e829742ba61f0b0b458d61c11161e8b05be8270c3c7608bb1aad4e39e770e28e786a682eda61cf08010ff28574c67d627a70ae1834d4777635870551825d42cea15db0eed8f49c564e1641044582a2c2b021e1b0b8d8596c3eb6173b0bad82aec14423d470bba8c6ec2dfa2cbb057a822cc12a60915043949e9e7b4e093517ae8aa72674f2adb12ed48e9e117608b29ed3c24d414ba2f4504ba88bec41b529a7852e8574c630e1d8305c18228c2bb60bdb0fed8222c3d161d8b0f8587b2c18360b4b154e835d45e4e3f2786a6859da5e4f080118128ef741a8209309593c20042cea16411a2d4f49e10020d350ae18eeec154616750aed859041116345b0f0d8c2c24c4f0a5d0ae98e09c77760aa304ba8776c17b608fd183d4e09e14ba15d30bbe82df41386097504598286c3b66098b059d82d4a478f173b045d8222c3d161feb0aed8256c638f349b05514871e14ba15d31263825d43fd60a1b1ddd8222c1316165b059d8991c17b924c78400829744e8e08b50bbe8eeec6b0e3c7506ba49d1e14ba0bdd0b2d8222c3fd6340c9ea3c200414ba15d31123859d413aa1ed50ac082f741442379b1323c270c16fa08b30f3182d4a448f0801052e821d42c42158105208aed41ac609bc9023c7c2c2d16088b0f458576c5b0d3b879a04859842d163bdd0f458b61e435a16a29ac3c7c2c76f6168a9cc3caa7412e92987844985c7a630f0a5d0f668f26c4b7627fb1b838d21c714a16a317a28576c2e6a21389a43c29742e7608bb044587a2c3fd6095b1783caed412e9370784008a41c714a173b045d8222c3d161feb0b45835d46ff609749483c20042d462f451f828576c2baa088b0f858c832540f08010ff2829742c1616a317a28fc142bb6088b0f858596c2e6a0bdd1bfdc5754641927fb8ff2829747af6225b0b0588bec17ba0d4d0b2d8256c11161e8b0aed820ec3c7608bb05518a3ec1a8632fb852687eda45f70a5d0b21822f43e7a0d7517ad8eeea51f71fe50ae9822cc4f2617730ae28338c16a53b7b844587a2c2bb608bb1add4f5ee14ba15d31c3d8348c13860b7d0bbe825d43fd60a1b04458262c2e760b3b0459876cc1a860b531a3dc5efc3e9a0b769c3dceeec50f7173504ba4c1ee15161e8b061d834ec16a62b131f2d4eeee3fd60c1b044587a2c2e760bdb1addce294154525bb986d8b2ec44b529bb842085602637708010ae9834d42cea16410ac08208414421f0d0fb985bf279771f11045c4b2ee10021fe5052e8582c64761e5d151d8b8ec2efa0b7d0469824ec1a760b3b054587a2c13161deb05ed8286c2d46167506a18590417a92e3b85518d8ee17b61e8b069d8c9e254772b7915a94c8ee14ba15d3156d8976c17a6203b1c1dc2f744f2626a30b2d480ee14ba33db0f9e8334c3c763bdb844587c2c553933db8b518d0f417b53ddb8f8487ffc139217ec92edc29742ba608b317d18222c2cb639e305ee8334c5c722920956dc29742e7608bb044587a2c2bb61e3b04ad8d9e42d4530db961e8896a41b70bdd1f1c87faa5eb715d30ff58286c1116098b0b9d82cec1166177305a94d56e60f20b5292adc574c17b20823059c82f4c3e853e5b8ed98338a5cb70a5d0ae98590c3e7a08b3050982d4a44b70d4d05bb4f16e2b860bc3114d4d16e1002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eed0aeb878fc50420a4d06a682afc10ee16d51d4f541863fca08150ae98774cce4208b31337856cc168615c50f9787dbc2f4a35810bdd87f1c162e3c24b1d0c2dfcce420cbebed0c7fbc183e3c76b6d0c27c43be22dfebad0c297416fa0cfd05518576c3bb60bdb0fed8222c15161e8b0ec587c2c3d961e2b065582d2c8d421e13069b51a868e4267210f099f284197d4aa18ee98281c3f8e0b173050826caf94308cd05bb8c094994308010ff289e7c783a1ec5049887b643c62094114f682444193160a184448205413e209e505a482f2412a977218ff282f144f3d67218bda8f1da8e431e1305bf5ec863e120a5d0ae987ffc3ca676013c10833b415da16ed0f768575c3f7e1fd30f1f9b88412fa0b7d047e99c0415460b090aed82dc41116099b04565b88614ba0bdd0b2d8256c11161e8b0ad587fac1a3608db0aed826ac771e28210b51833bc653e0bd90eec8353418722bc1043b5e0862ba61fff2080926042b0a1f130459856cccd8257c10beb8765cc0023b96abe0d77049b8217b7300096f063e9a163eb5e0c20543ba61fc70f3382c5c12aa3cd9062e577063ffe0d3f26e0c224c14ba55c185ee997062cb66001044587cac3fd615db0551947063fca0ac5154e9bb04681a391ab760c20041ac20d750fa085762cd8308010ff282974ce820c0705038781c3b7617bb053d87a5c68de1f1704be82f742cb6095b044587a2c2c961f2b0ae595d04604a5f410ac082b145bbd5f41840087f94783a0ac51ef055d06c6820ad6b3a0c2974ba820ad7044982f742cb6088b0b2598d063ec22358a1a0c5c2467fe0b08aea0c29743ffe6641069f882e4d2820b7d047e8eeecf1016941852e82f742cb61e5b044582a2c3fd615db0f6d9e204154609350411599063fca0a5d25c092904fb021708a520c3004b8820b090afd826ec3d762340ae20c224c11120a5d05ee8596c125a088b0aed82a8c3d86778104d4856a451c609bb0b338305cdf030c5d0fe685b4aef030c01044482d243fe21fb10f7d8f14c2f014b81b1c085c24f3020b08b1c0c7f9414ba7d818afd99c041376097d048b85a5c17ba0ac5105f5e606111259818f789a60618e20b48a4c0c300414ba750104be82df411fa346f05518eeec2f760afb050394c04ce02170905849c204b90217810ef887fbc12ae4880ae40c22243f021fb105a4827c43fde09571dee5e2063ffe17d7069f9220668120974b840c300458060c01044485a843de21df105a487adc3b921f30b380c59742bf61ffb04dd829ec1ace1e17143754c062cba1ebb063d826ec14f60c170fb38a1baea030a5d0ae982f742cb61e5b044582a2c2bb6163b055185dcc19254101852e8562c6b0e1d8b05be89c32ec030c01044487ffc7cbe2e3f0bdd8281c3f8e1e67058b8265c7d7e17090584879342fae1fbf1aff829dc2e9a1ebf30008b3fc2c3e17812800c27c46f3d6001852e8574c3e260893045982f7477ff0d431c128596a67ff0c01044482fc47f3d2dff9bcf85e026bff08010600822247b7e33bf1c7f8b3fc2f021f810fd8856041692358704d4856a46b7d2cff8fff877c43c9a161e9c7fc29742ba61dd30f89822cc2b6609b315bf8224c17b92b7f8400830043e1208890ff2820543ba61fff0b2d8256c16b6088b0f458762c15d615cb0ac58c0942b021f810bc087bc416921749043885f241792094904aa82d942fe62381062e85bba677f1fff0f2687efa7b7f0c010fe08b00a6b7f15d30ee987b0c2ee61ff31de4822ca7d7f1ffb155f829ec11061e170f694aafe2cba15fb0ffd826ec14f60d670f0b834f419061ed2985fc35443e1920bf8b2d8256c11161e8b05758576c2b9616a3055187b0c587d2d3f852e85cec1176088b0f458576c12b6383d05514b8fe2cba1ebb063d826ec14f60c170fb38e6343da52c3f8f84822243fca15d30ee9822cc604a15b30fd9826cc3d2a096505b287fcc12921d9d14564b77e10021fe5052e8574c3ba60bdd0b2d8796c12b6088b054587a2c2c960aeb0aed87c6c3db615cb048d822ec2d460aa31812822cc3f660d430f618f67c3d2a15b30bba878c412ca0d6504d9858843fe608230b8e82c327cbf16171a378220c3da5265f860082224122e0b170f8b826ec2f760a7b0afd82eec3c0e170905848fe7e2f0215f11bcfc7ec41691279f9e0e82762773f1fe5067882d946899239f9acf822227b3f0d5104a88208a6b3f1ebb05dd826ec2f7615fb050385c2416120c710af882d22753f1e1105fa4aa7e2c220b38994fc20043fca289f06ba8210414820bf51b8f4a27e10021fe506a087d042daa371f8fa185a9416713b1f84008598412ea0d750486835041461351f840a829742ba608c50b1287f14184a2aef05ee8596c12b60b5b044587a2c3b161f2b0af587fac2bb608bb0ac585a8c1546177315f7899bc1a260c1e95f7c574c3ffe0b7f069b85bfc3bde08b306a185efc7dde21ef85a6832fa7ddf2a9d06ba85764681a1e1905ea4abbe14ba0b7d05518576c17b6088b0f4585cec1a7629870ae98244c18260cd3060f8cfe416dd2b6f840087c243ffe0cb1055885ac43d620c490f078343c3c023e6f9e978b9be3c9a1ff69b37ca81411a5266f91fb8574a74df1e1305098ce9a64df0a73062e489be6b9e0cb505564b1be17e217809a37c59742ece16171437c34f43da61dbd0b694febe1a7a09bb06b34debe2b6a178093d7c29744b5e16a30aed8222c1336165b1ba782f724b5f0a5d14578cabc555e1f3b045d82a2c3d16159b04ad8e2ba555f2b2f0ae94cabe14ba15d304e1833cc17ba220d0f2d4e2be521e0bdc9457c29742ba60b7d0bb982f7412b61e8b045d8acbe11660d4305a68303a7a5f1fe5040a829742ba6230f0f4785c2c459e0bdd0b2d8796c12b6088b054587a2c14d615db0acd858ec117616a305518cb4c12da25cf040985dcc192608b30fd9876cc771e0af7066287c126b9f0c9d06564973e2ba629a906a18afda639f33f70ae94873e2ba61fff06a185d0c116617ed044882f0c43e122cf840a858944d1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b0f458262c3e16165b061587bac17b60a1b0f268e84c2d460aa3054f8d02469355b49b5448596c2e760bdb1fe88795ac6931de50f488ca92fa930a5d0ae98596c2e7616bb117c82f72ca931fe5040a8774c3ffe1f7f067f8343c3b3e1edf0fdf9892413f215f905fc829bc155e0a770ef287a443e6209b3051487de43ce60bb8b124c29743ba61fff39c4878ec1a76088b0f458596c17b616a3055195e243cba1e4304a18ce9c3d7e0aaf05b985e4413660b1d051455e26102a1dd30fff9ffc446a215b3116c829bae7130cd3046982d8c92e143898ff2878ec1a76088b0f4587b2c3dd630250f4a516262f22091d0514566263dea16a2b4c4c7dbc2c7e0b630f218e812c3130aa32ab88c6142bb55e899e2d8574add130889040a82f2418ca17090bec857ec13761586b544c7f943ba678890f2694224c74217bb0f3382c5c891209b30ad982f14ffe1448984ce957c2f1130889258482d24140e17bb2844c7934149a63a10b1f99c2411a67ff1069d8350c77d967098ff285b142b8a7da11ac087dba96131fe5040a858a43c9a0a4d06a698e842f6e163f3084856ccffe216c50ae29f6843ede44f10f72821945db16109840a903c4132a7f710f848574c3ba60b1704cb9c02413661ded042e82dcc3fe61ec305518576c3bb6088b054587b2c3c36173b058d825243eea08b306888350c3fe970098ee98799c162e24d9062e5ffc65476266eaff8c57ec2cce0c1737c085c22afe30a830f6959fc66c0615fb05fd87fec137617bb053d8245c3cce1e170b69977c6abe21dd304ce9d7c62dc609b2aaf8c307418b965f1865b85d0c3f6d79f18600877c43d420af90bf25c7c618021ebb0b7d85e043be273710bf25bbc6ade217bb060e9af02ade30bfb1b0159bc644060c00a378c2224102a5cf10bdd82fec161209a90ad482554633a0c5cae78c2224102a1fc70f33825543b520c5ca278c2eec17f60b0919de827c416dd70f18ba18e074c1e320471e0e503c6bee27f718bdd8b74abee308150ee987f1c162e3262abb8c222468de67010bdd85c242f926bc0a5b8c85cc3fc97371860085c24161233ff3bc0935c42d420af8a6b8c30043d421ff0aab8c2a8c3de620a50aed5e5c63d76080719de82d2292e3165d0ee987ffc1026351f169f94cc4147a1e3d0f59830dc14fe08ff2438929c4123d6a718ff68daca94e360010526856faa4e30c01044482f1c3f8e09bb0bdd87aec100e0bfb3238c5c24161216712cc085e02d0e33c1d0498521c611120815052e85614d6625b310f2985c2cea020b7d047e833f4154615db044587b2c1756089b04cd9dac42f760a070fe3986c412aa09650f7285b941692166f0ba485de448220b5128d8c35343ced61b1840a82654f1624cb105b8827c4cd6176b185fd8fa74508166b184448281c3cce0b490614831742e3a08ad0f2683534159a173f1a6e879da99630b090afd826ec3c8e08c714c25e2c6111208151ac087e942f760a0705a4827c4161215fb0ffd826ec14f608c70f0b82d14150a16d2ad98da5843bfd6b318ff287db4dac21dfea998c20543ffe685105ca82154e8a24631047682b3c3f7e28810b858245c162e1f1705bf826ec2f760a7b0689857ec3c0e0c1f06b6958c62e1258d10584518c6102a1fff2080988c410fe170b34b085dfac4630c01040a859743ffe603105f487fa4139e170b1700828bc1a2e0d130edd8213c198e0d44b018c2224102a0a5d0ae997144d1a2170b17008245c162e1f1704dd85eec14f615fb0bc382eec3c0e17090584826c4b1a269610b8f834dc3e2660010449822cc2f7e0bdd0b2d8256c11161e8b053582bac2bb615cb0b518290c3b661fb305a1826bc85a21def19de821c4169142d18ff283314190a1f05040c876143f721e950ac88c09416ed58d1aaa882222d1a31fe50fff85f5cfea216ff0f098ce5afea30889040a8774c3ffe1e5306858782c13660917058b87c5c137617bb053d857ec3c0e17090584995441126161f2aa8d4004508165518ff2829742ba61fff05ee9d4042cb6095b0f899800411161e8b045987afc3e560aeb0ff58576c2b9616a3055187ecc158a51c1069f85d34edc20a76ae28c7ffcd2c20d6d2f885d146102a1fff04bf82bfc2e1669610bff5a14614ba165d0ae98774c3ffe5891049e82acc3c6e097f057f90404c9225e9126c882f742cb6088b0aed85a8c1546177304598350c169a0bbea6c8d96447fa61e130bff5964618020889060b8785c13760a7b0f5d8201c3ff617092e4882c22bd230c010444822fc532e1e531fe98305c3c2e09bb053d87aec100e1ffb0b8482c2499225c9184499b684163d4c91852e82f74cb827500b248c5db43eda6721045f56246e6226711304887ffc1ada1fbeb048c7ffcde2269612f88c2db42dfd6f118ff285db43eda6d6131d059c463fca1fff0476821fc3eda6d610bbf5cc4611121dd30fff9404411da09ed0af68775c2d9e087f2080831742cce1e6704dd85eec3d760bfb0b8496844143e35810577918442efe750104be8d1ba8c231fe50ae28e9bab4230801060087f9414ba0d130bbf8d1bc7cbe097d049f82f742ce2165b0bc082b1411161fc10f9587facdd821580a808c30042cba15d32ab082fa43fd20c57056790404cdc2084f0f899cf8411656be185518c7644f3d73e1852e9f784169e49612ae05f78611261fe5052e8574c17ba165b04ad9800411161e8b0fa787cac15d615db0ae585a8c3f660ac50ba6822dcedc33025101989e7acdc31f090ff28205414ba15d30ac293584bac2750105be833f416260aa304598576c2fb615b304458262c3d960bab04f592d841a8a096504ca85b94668a3fa50ec785d242f1e177904a48269412521ec50f4a52d86118e0ac704dd85eec2bf64aa10b84575863fca6d6185e28e9ba9ac30b09156285d12aac31fff3d90905843f7e16ff34b0c784c572d4961852e82df411fa3bbb1cc3505863e120a5d0ae99d68417ba165b044587fac1a3615db0b5182a8c2ee61e4d31d08344cfb425061067682bb42dda) (ReplayFast.packedGroup 6 0x17e5057c87ff464a61ed2af02c7b8c13096e058ee99a5e4cc0a0cb3377859816bef25c052d7c5e8162dc65804ad02c793415ad6a058ff28592c3e5615d90f0c89e2410d23734ae02c3004c00a1df10bc087aec137615fb1b015e0167eb2165cac02c774c13660c71048b8a63c2e11600586009efe417e26ef10bc0858746a2a1ebaabfcc7f94158a1ec505b75efe69bf23602adfcc29743e5615db0aec85a8ccdf22a9ca1fcc35342f6d7df9860085e04580a1ff0a6fcc774c2bf60bfb0ffd826ec2f760a7b0bf38245c3cce1e1704d98587418ba16e31be95bbe610020a5d048c878646c8166f98f218dc342b157af99812824c2b5f30c01040a8774c161215fb05fd826ec2f761ebb0f3d8271c122e1fc70f3385e04136609550b0e831743b6a0a8d0ad08d89416b217e4afbcc30042cba0923069e8359c16ce17670fb3826ec3b7617bb053d857ec15ce0c170ff38281c18f6170905848793467fe17810ef88594cafe16979840a859742fba73b9399c82b8c2c3a57b904aa991e42da667011a378305c161217bb04dd8281c3b0e16470ee38799c152e0c5d17c983234118617d938f8591e6fe72264906b98ab94112e0c97054b826ec3b7617bb040385f9c3bf65631305c85c22af7317c70fe3876ec2f760c970b0b899245f2573b98444820543ba60cb32bb8877cc2be609550fe38209c2f760a7b05fd8259c2e1217c9062e5c6e6102a1fff0fbf833fc2fae0d0f0f678767c3dbe1fbf185c9aae412aa69390fe35aae612ca0c71289c5cae63fca1fff0f4c87ee4155e17d90b5283064f3e20c850f61859ac5c820aa2ac5cc574c2d1635870f4582f0c474d60b985848cffc2ca57f3986008305c3c2e09bb053d87aec2fce1ffb0bc082c2417e21df10b295cce618021dd304d98245c1a2e0b1704dd876ec2f7615fb0ff382eec508249391a375a4e62f7656f0a49cc2c2458de1652a89cc5c242bf61dfb05fd87fec13761dbb0bdd829ec3d761e4704e38359c122e167b068387e1c2e8e0afb0f538785c131a1dd30fff909642dde455904d987f94102a1fff0f62917642dca0a6f1e288347414525bd9069f8bce4e7b20a7704c887afab7b3165d1f5f92364611973d98fff8bce4553a0a770f488d494155e1fc10ba18b6142daa3f04a2ecc30041112165d0ee987ffc2c3e17e5043c9b36410520b1d0539879cc3d7e16d304e9827f41a7a0bbd0bde85f043f721781055782f44e1e21f31053b5b3662cba0a290608943647d7e48d9069e827f42dc609d2a46cc2b8c190609d2a86cc7ffc1a7e5b590bc882644155e0a77060c87d8472da30251676824c2b6b31fe50fff8248c3d7e0ccd0f4882abc2d4a0c190ba18ba8c19720bd91bfc856aa8ab31fe5040a8774c3ffe0b7304f2877943be6161f05378fafc198a3c51069f8aa742b3209d90f95832acd4b3088b0f458596c2e760bdb1a68509663e121fe5040a8774c3ffe090533cc87b8c136609e50ef2877cc2c3e0a6f1f5f8eb2478a20d3f04a482b14553a159905788f132cf331e851f9287812f7330815063885c242bf61dfb05fd826ec3b7617bb0f5d8561c1ace0917068387e1c2e8e1fa704f38325c15f61fc704aa82594cd322c3d374c57a663b560cb8b74cc30bcca514e998ba185a8ce0521ff4b34cc200414ba7c990b7487ba4189e08cf0ae785f3c40460c2ebe4cc7ffcca5258190fbf833fc2fae0d0f0ecf87b7c3f7e30b904c687c2414ba1dd332a496864136615b33ff88f18c3cba2e0504a48ce9c1a3a0801060087ffc1452276306088222c3e161eab0f0d99ca43d7e09910bc882e4414ee0aaf0bc08c09412861fc10b51886d42b021ddb0b1887c6415160b510ed582f643e715a19840a87ffc16e609e50ef28ce9c2c3e0a6f04898296469394c198b2e8774c12460bb90adc879cc6d3958198ff2826343bf20801052e99fa41aaa0b550baa87c7c11be15df0bef908a2cfd30a5d0ae99aba413460ba30499834cc2c6e0c8f0be98cd4c19a60a430f1d824ec1a76088b054587a2c3e161ecb04758252ccdd20a292f749fba62e863648af74c7abc3d2273c904bb82e94871166e9850e927243b7e17430f575aba63e1215d320b4906a419da0aed0b7687bb42bae160f063f8307414526bc1060892da4157e7f690469925c45c0a1e4334145fda63c76093b069d8222c15161e8b0b2d82c6c17b61ff5276482a8a96d30b4d0fa6828343c7e087706b98298c19a61e3b069d82cec11161e8b04c587c2c2cb60bdb050d8d024c2d331c70b51505a63e1215d3049285c941aae1ef70bcf90ea414526bc1060895ea42d3e0b4d0fa6828342f220a9f04db835cc125e0a630669878ec12760d3b059d8222c15161e8b04c587c2c2cb61dab05ed8286c681231c7045c55ea689920cd305319ab241ae6176f04c2820643d722ea3049750ea6102a1dd30b0e828741366169f04f28779489920bef0fec8334c11a6091320948834c125d41a9a3648205414ba1dd32a548587413660b730ef2877cc674e1e5d15b7925c4ffe2672104698be8c1a7633eb044587a2cb69154a9852e828a4d7820c110ad99ffc43cba2e0519d389d8c11161e1b339482934181e67210f26858face5308010f8487ffc3c8616a334148776c10221f7505458cfac1636085b0669820341ac617ecb294c7ffc3d1e1e5f05ff85bfc187e098d331487934c74141298444859741246161d0414927246d3a15b8b314c7f94102a1dd304fc857e417f20d6f04d798d2416ed4229afe485d7c183a0a2935e083044d0520a4306b98298ca0520cd2b414c5a8c2fea702999828776aa0530b3b04c58286c2cea2584afe4c2d34143a0d5f05149af042cea0a0d0ad98be4c77760a6317ad5cf2610020c0124e4828a418221d910f4885e0412ee1fc118128560412620c4105208c00a93930889040a8774c2c3a082904d982ee43bca1fd8a764c29743c860bdd0bbe8dd128d93170f339096b263c9a0b3eb564c29742cba0a6305b1835cc14861e2d0b5188ee42bb60d3d0445825f47e7144c98f1d834ec1676))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x264929e28be4c136553b58b84877ec17f61dbb0bdd8341c3cce36c30514556d668123734b2dac24c43c621e1114f6566d618020889040a8774c1ace0b670bb387d9cae4a09bb0edd85eec14f615fb054385e1c178e1667060b8291c2b8e1fe70ec3831ec2e120b090fd8821c42f920bc90ee485e04d2f20c5d35e0825543be216a10bf98df4c18e60c8d3cf885f643d321fb8b39ac5c3c15ee20931d518b482d66b0889040a8774c18521665119283172fa6b1fff0fbf833fc2fae0d0f0f678767c3dbe1fbf0b7f8e2942e7608bb044587a2c3e56168b04ad930d4cc6a16eebb1ac2004a46a0a5cb31ac200414ba1fff33ea829dc129a0d3f291acea4c553a0bdd04ec8576410b23292a61ac205410e21fa50b84857ec3bf60bfb0ffd826ec3b7617bb053d8791c122e17470fe38785c84b20954abeac7b8c136567d5852e9de144f3e3c1d042c8576412320bdca9eac2224102a1dd324ca8265417920c290fd2831942cca1fc9374485c242bf61dfb05fd85fec3ff609bb0edd85eec10f60a7b0f5d8311c134e0d67048b85a5c2cf61fa705f382bec3cce09270f0b826cc16e65755060085974feaa3ebf0549834f4190609d3053e859f416ea17c11bd75fd56125a16cd0616828b43faa1fe2abaac24b43fca1fff0b6696e543efe0cff0beb8343c3d9e1d9f0f6f87efc155e16ef069f857e4131a165d0fff9a9543f5a17ad0b7f828b413c60d3d054987b4c3bfa27d90f7e833e414de7995053b82a343e616a558fff9be542dfe0a5d0b2e87ffc185a0a2d04f1823541a7a097d05498308c3da61dfd067c829bc7d922b0d154e82f7412863f04afcac2ef413a56f958ff2829742b8a33a70f2e8d0dc16867ff0adcac267418b96b95981c82912972b08010f8482ac42e1e1e8f040087c243fca0cb10f5887fdc15ee15c5137b5e6563ffe6a65139c879b2932b7d8536d2824b4a52a1e4d3f4ac31c4183a17090afd877ec13761dbb04d38341c144e1fa705f385b345a655295860087c2411121fe5040a859743ba61fff0fbf833fc2fae0d0f0f678767c3dbe1fbf0b7f87eb41a7e0c710b84857ec3bf60bfb04dd876ec2f761ebb0ac38791c138e0d2704538269c14ce0d67048b859ec3f0e1fa704f382f9c192e0afb0fe385b3412aa09653d3287afc131a48150bc087e04106a30b90616858b410520d1d053185f041366167d0ef2827943fc60a6f0b0f8241475922d850b628344c12920c591dcf8e0e42ea548158ff287ffc3f8247e504fc857e417f20a6f0557829dc2da21e910f9851f963e1208150b2e8574c3ba61fff3b72827943be216e504d9829bc2b660d1d3fd28eb24145a0d3d04a485f8c12fa17590b028dcac9ac208b3040985f0c113a5864bb72c7c2411121fe5040a8574c3ba61fff0b0f85b141a26516505b9832cc3bca0a6f0fec8eb245b0a094905789b5943bda0829260c82abc2e8617110b5193a642bb61ddb044582a2c3f56096b0f0d85cec3b560a45042287dd411663281052c830143f862d12b6b2c30b4145a1fd5053187f8c2ea609050f1d8222c3f56096b1ef1545962cba1dd304d987e742fca0d1d3fd2834f4136a0a2305e897492f4cb17d5048e830b2d4cb179b352c87e6ae4cb1fc721d285eec3f620bfb0b8457196f90a0caf055f82c4410ed54658ae9822cc460a36a2bc32c258c10e55865b0c48574ad0cb0917132f826ec17e215fb0584501962dca1e04bfd2c8ee417c61e2cb7d2c570c1a6a0d0cbbd2c29742ba6165b0b9d85aec17ba08b304e187bccfa921f130b8f50e9618020bc7112087f1adb4b0c01040a859743ba61fff36c287dfc19fe17d7068787b3c3b3e1edf0fdf8c2e4998a49c5319295c94d14a4ca50b4987b4c2da61dbd069e949c42bfa09550bf988e7c2f020bf11ac7532962cba58052f9287b4c2da61dbd3522834f2d14b0c01060b8785c13760a7b0f5d87fec48815f258b2e8264cfe7267c5069e55c961ace17670fb3826ec2f760a7b0afd8281c18f64340b192daf14b00a5a45269257496189a6d25847a87a329a4b0c01044487f942cba1dd30fff9ef14cf8a0d3d06b382d9c3ece09bb0edd829ec19f615fb054385e1c3fce0c7b0b8482c242f0209b10438877243f8216a10ef885bbc3e6216530b0f8331414ee16d30531831cc3d321fb90557830642d4a0c853fe2c29ac2cd6088b054587c2c11567784b3e2c2b8cc8f216d2bde2dfce4ce023602b5e2dcf14131a4dc4b9e2cd80ca78b08150ee982fecce0217bb0ef98db629b8b08150fff82a4ca4e2095506388ee3cd98a1708a4e2c2224102a1fff0be485c242bf61dfb05fd87fec13761dbb0bdd829ec3c8e09170ba387f1c3c2e095504b29ed14131a42593662d15642ddd4cc5840a87ec42e1215fb0efd82fec3ff609bb0edd85eec14f61e4706b38245c2cf61747064b87f1c3c2e095504b29ad12f68b1dd3068e826cad68b08890b2e8774c3ffe098d212c85bbc8ab209b334a2834f415c6650504e9820a42f7a24a4b4a2c5b8cf00949458f2685edae28b38cd0f9d5451614ba15d304b585cec2d760a45045987df43de556459fd7857eacc8b7a451a0492912f48b262d052e56916b08a6a45bd029e012948b08010ac087f94505a1e111496828c410d2302506688272cc88b0a8b0625511161a9a0b36bc22c35343b6d58458f0b829ec3ff63602b822c200414ba3c1d0ac09de14700a15ef0f7782f72ef0b08011e0e856043c3215d8bdc2c7c242ba60949059287c7c2f3e176f377c82c12fb0b7b9938dc9b616180208153702876043f6217090afd877ec17f61ffb04dd876ec2f760a7b0fbd87a1c2b0e0c4704e38349c114e0d67048b8341c192e1fc70f338785c12aa648539825f2163e1215d3067687bb4157e4e99065759216102a165d0ee9832cce7720a930bf982fcc3bca6bc10f69828742bfa08f506a687f443d196705840087c2417c208110f6b93a642cad73058b2e8774c1366161d062e828a43b2217d932829e4141a7965058571899241ae57905854683234e20a159333f85c4162cba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b0afd82f1c148e0bbb05c387c5c2e120b0904aa859c461723ccb06a6896e2b9bb0c010f8487f94102a15d30b148b74c2f760afb04438591c3f8e172705538799c162e099704aa82a94e4ba09f90afc82fe4192a0d6f04d782ddc2b3a1ed114ae8e58c3e9a0c5d0f9882dcc2f7e1ded060885a44157217810b7c87aec3d8609bb0afd85c241362565d0b918350cde3a08b2ab2ec7c242bb61ddb044582a2c3d9617cb1e925c9761a9a1dd312dc8567463160c5d0b3887fb4103a1709047a826cc2bf609bb0bf38deca90bb0889040a826546b7a0c010444820542cba1dd305a48201c140e1e0704dd85eec14f615fb044b82eec2ece1f170b84859c42f021fc1374e8353416ee25b9139c877941366160d0526820742f7e2d2b3322825f41a796e9d8ff282fe444b5769d8ff28582c3d9a5b1d254e8313c963a0a9ea54ec20043fca0a5d284e85ba43dd209e90af48215c2eee15cf0be7824042eba0d4f0fd68808c2e2a2222a84ec7f94f39a7b1d210e82fe4e2d96f1d8b9d832ec11161d8b05e58772c7a497b1d8fd68357ab63b08cf0f1f92c763f5a79ccb98ec2224102a1dd32b929a194473e67cd0afd877ec17f617fb04dd876ec2f76087b040385c1c18ce169705bd85b1c11ce1fc70f3385b9c169215f10f4e8eaf418ba095505d487fb4103a7a6d04d950876180208892696985b41692080706038281c2c0e1e0704dd876ec2f76087b053d835ec19f615fb0bc382f1c2cce0ae70f738225c3df60a470ae38339c3fce0bbb0bb382e1c3e2e1709058499f343ce216713d16918b45082178126b887f042d4209a10526820043fca08150fd687fdc15ae163f0fb787fbc1a267b6d04ca9e3b43e5e0a510b5285d0c3e6216a3102385edc3bb61581058882a2c16325e98bc76c20542cba1dd3049183534aeda1de504d98314c103a0c5d1695832347e55576d8fec85f94a5ea5b94bdb6c7f94102a09550552835342f6e3ccb0fd78eb241aca302521c487a542ea609eb04b182d8c131623050bed82a8ae2db0d4d14ce545b67fb20bdab0b6c20542c522dd30bdd87b1c3cce6a7128fa82a94132a746cbd36d1f343cca1e7106a685a343ba2088d062887fcc2b5a0b9305e68ee6ae8db0815052e8574cf45a462d23568e58c2f4a0a6505b99c0243bda1fad0ffb858fc3ede61ad0b5182a8c3c860d431182822ccbd121faf0b9d87cec11762d3f1b958222c15161e8b0bbe8b08c15d6159b052d8326c16e23013056687ab2c35b15d30aed8776c11160a8b0b9d82aec11660d433c3251ab63f5a08010f84829743fee0ad70b1f87cbc2e8616a30aed8776c11160a8b0f6587aac2e761dab0ef582c6c12921f11045c832e417b2672d2e86877b4101a1f410f5e87752ce5b1fe50ae9879943ede15b3040e85c6411660c5d1182823941426171d2ab8534b611121fe5048a857142d8a0d532d1682d245ba617bb3f1687fb4ba1a762cbf16c2054a3ea562d0bd29d8b63f5a1f6eab16de8b4d85a462d8fd687cfaf45b1fad059f568b6100e0a0704dd85eec2bf617090f38859c450820b6eb616c20542ba61dd316e9947d42f760b170fd687dbc2c7e1f2f2e86821942e861ded04d985a8c16e615db19228776acf9b3b41060051f362cba0923102585a343ba2088d0b388a38c2b5a0b930be682f341a7a3b9b115c826e42d061e7cbce6c7c243fca15d330868b0f43bf2644d2b66824942e4a0d570f7b85e7cd71956cd8f8482224102a15d33ca682bb42dda15d70b07831fc3c7e674d306682d24a3ea17a506779ce243c760b3b04458262c3e16165b05559d8d2c19b08070503826ec2f7615fb0b8482c243ce26e8cb3a6c2224195e454d0fa687fb410ee418d0fb082d24100e09bb0afd85c243ce20cef060c8f0e4e711454d86a697192f29b494d0b8789f5c167d494d8444820543ba64c4d0f3885c242bf60bfb04dd85eec100e091705a4974343bda1fed040e947d4136617a505b999c14e51a1ff7284653136f91a1ff7264687dbac89b0801052e8574c1aaa0b550f8f8237c2bbe0d5f0b3a8eeec3fd60c1b050d8222c3d16098b0b9d82f6c167629c2b5c6c29341112169f2cc682d24100e0a0704dd85eec2bf617090b388a10417de44c91ace56636102a51f504ca91324dde9518d8515827ac7425418d96e985eec3cce36b2b746c33bc2ce20b7139c48a1043c760c1f04458266c1a260cacb946c2974ce4233a70f2e8adbaf91b080133908780497294c8db9c4834ec3d160bdb055185a8c149a163f34c48350c4f25508d844487f94102a1e710b84857ec17f609bb0bdd8201c169216292e8687fb4a3ea17a50f97857e41a9a750d0bdb57436102a7009043291bc2ea1b081528fa858fc2f4a08650b0687cbcc212174304098d9bac21b0a5d0ae982774134615a30f19824cc1a66163706478237418661f3f05a9878ec1a760b3b044587a2c13161f0b0f6585b6c12960bdb050d9a034b01b0d4d04bb5a0363fca0bf918a88a0f415463b1f04115ffd67b3e1e30affac20044f3e3c1d0bcc8db32afeb17bf0fc682dda8feb0aa312829f522b7eb08590ac05afd6f2e20888a5fac2224102a09f10b7289fe287eb358735f05f7d62cba1ef90ff987ff43eb175f58400829742dd21ee90af482e3c6dc60b0538facbff4115551f5a078820748de141f58ee9859cc12e60a2cb77ac205411a6359d06698204c3c260bef1069827c4125e17a5265854bd698322e9d0fc850bd611121fe50ae9835242e9253d506058282c2c161e15044a82a54131a7d35393a87a3c3cbe0bff0aff830bc1a6e0c3f05bf822cc2e7608bb044587a2c3e56168b04ad9f5d43c9a0cbebebac5ed4102a7e9534329c994f4ea09553b1a877bc10e217090afd877ec13761dbb0f2385d1c553a15d904ec82064591a16852032835baf4eb088905e4830a43f9253b4b93ad66d418e217090afd877ec17f61ffb04dd876ec2f760a7b048b8325c3cce1e172ef89ded2e0eb1f050535859ac11160a8b0f858596c11567634bbdac59743ba678050b69834f4d66a) (ReplayFast.packedGroup 6 0xb130b8e82274dfc616590ac087e04508217bb04439408c3dca09f110255bf8eb2c60800a7f1c5ba43dd216d8abf1c200414ba1ee904f48e68ab7c70a5d267192f8e10020a5d20f182f7413860b1305518d61c2bb61fdb3fb18222c3b160a110fad82d2c2b0216b50b7e8288459b941e38f8487f942ba6165b0f2d8222c1516164b05758576c18960aa324b182bcc595952e38ff288c1411ca53632ab891fd4ea014ce3ac5c87c7417860aa30aed87f6c11161d8b0b8d8596c16960bdd20b19a1c2fec715db0fed8222c3b16084b05a59258acec70a5d0f658572c11161e8b0aed8256c6465536384e182c4caae143638f8487f9475923e21047282524604a15db044e82d444e4959638b7e8bfe4462549638400824c42c62082106685058e10020a110ac082ad4617d4e63840087c243fca161506728252417c217e10b185298e10021f090ae985a043d020cb1055885ac43d621f890fbb82fdc3c0217010544856249f4608f30bb987dcc8fea1f1305899d402df471669060453e8e14ba15d33b5182a8c7c420bc306798270c17ba165b0f2d8222c15161f2b0595835ac2fd6159b3f9182564b3461da104ec5668ebd466382b4d1c774cd0ca239f33e6826cc17f6081d1b4757a8e3d5a1eb5063a82762ed470a5d0aed8776c17b61fdb044582a2c3d161d8b0425825ac1336165b0fad859ac18760cab060d87e6c1a760b4b05ee825f413867f2304049bc8cdb7a6382bf91c7f942eca0844b791c5bdc8a460af729618794c3d9a1fe50fff8238c3cda08850f8285cd41a2a1ead0b7e87c7417320cd90668878c488894523840a8774c120a56c30f479288c6b025a030bdd8281c162e0a973221826cc161208650ffd829ec3c2e081d32825288e3b426dc325e187fdc2e6a1e710ef187ab43cea171d046a9df0c1a1209f1281185eec90471da704339af0aa04708890ee98281c3cce0b1705a48d09418b977c38afd877ec13761dbb04d387e9cd78716cd0b1652f0ea8066d3d0af18320c3d7609d304dd8305adb870c010444820542fe21d93338094c0468de0d090bdd821c414e20a07044382d242f021ee50f4e87c84175156c38ba987b3419c546c38ff2829743cba0b3d0efc90b0ca5871e8f0fd68b9ba858715d30f299190cf2860af7048c963f411160d2b04b585cecba862d213ba1822142cd60a8b0eed94d0c1546654312665dd0e14ba1fff0f9e87d8c2d460bdb0f45987f43f361e6ca9a1c22ac3bb636e31f1082562ba871fe51490826943bb62ffd30215950e3fca7f830ae95e50e2cba1dd31dc7879c42e1215fb0ffd826ec14f60d67048b8785c1a7a0a932bea9e0128c871fe50f0a82c54714a173b0f9d8222c15160a6b06b59810c15ee278f04229680c2ded644384448205413e21df105a490bd43f4a1595155a5810e14ba538305825fe0e182a176504598a4842ec61ddb17fe87c128f071fe504a185c642d4a2aa2a5c1c7f943bf26382a9c1c5af43e0963838ff29dc0ccc064203284182f143d8a0ac50f4782bdc2dee35810bdd82c5cc3066c8317375860e14ba15d30ee982f74ea02165b0f2d8256c11160a8b0f458576c2b3608bb05518c73c116615b304d987a4c771d6c838600825f494fa088b04cd85cd484fa6701298082c24431a2802a841d59f494fa088b04cd93c0c80061e8ea781d8cf45cdd77038ff28205414ba080b0b858b80456de1e8f048b82c5c3e2e1e5d05e2826ec2f760a7b19d38e9bc2bf61e071bd18234cac621e3b1fc985bdaa2070ccb056585b2c11161e8b04c58596c17b60a1b30b45980e131a420331018b9bab407165d0f388ee3c2e1215932b225880eab7a5c02a101c7f94112a6c7cae01d400c17b61e8b060d9200aa807165d369e831ec5c7e0a7b0ac988b3290070d75056a8a6a2a00716a30f218a6a280075a7d2b3e82cf4affa1ecd3d5e90ff2affb15d304b5835ac2ed6088b05458762c2bb61f3b05cd9a7f287fb1e4d0ae987fdcc1fa50fd1dc782bdcb1fa088b0b9d987f4d3fb0aa31490993f42ee62d20b0fec7f9414ba1ddb05ed82a2c3d161f8b0b3582c6c10b60cab044282c142bb21f3d055e85d8c2d4a3ddb0fb082cdc11221f4d04068303ac9fb0aa314908c73c5a4158fd852e829ac2bb62c0d0442543f610266f7cb07ec266c11161f2b2ade85762defb1fe50fff995f42b2616f7042282ab4195a09350bb283274149a0d4d062d8303c166e088b056a87d843fd60d74b2bec597412460d3d06b3826ec2bf6166705738305c195a1709054185c7413a6767d8fe683172acfb0a5d05ee8596c11164a7cad3ec29743cba3e6ea53ec576c154627af1e9787fda84fb081305565f1f616921ef10bc05b1f63fca0a5d0fff8302c1416160b0f0a82c54714a1e8f0b9d87cec1176088b054587a2c3e560a6b0ff5820ec1ad6159b052d8256ceb7a0bdd36de87b3411c667351dc78204c44dd6dbd852e87684867975bd859e996f2ab7b1f612222596f6997a7abd058282bdc3ce23b8f0b848204c2bf61ffb0422826ec14f616f706b38785c722a5bd9164a5eaf6102a0819048c8586415ee0cf70f388778c2f4a170913d282612997b0815052e876842bb208190f5e824642c320d75057b833dc3fee1e710ef185e94da7a3e2504c25dcf612323ee2ab9ec222c3e5615db3d9ece2b413b15b3d8ae987ffc155a08ad0fb983272c67b1e13144750cf613b20cfd057e82ab2da7b0c01057087b842f01553d847482052ca7b17990ac0514f63c3209192c9ec560410b20bdca49ece6342cb9713d840087e843cc21580a09ec34f415c609b2af1ec7c24153e1ff70f1f82b5c1291663d8b81830fa8c7b1e4d04c69da743d1e1e5f05ff857fc185e0d37061f82dfc197e731d044487f94abba0895054a8e2942e7608bb044587a2c3e56168b04ad9df74c7ba4fdd9ade82222efbb53dd16e985eec2c8e172705538799c162e0997392e54f76111263dd85a48201c137615fb0b84879c4ec6a1deeaaeec2224102a485d2e6e82d24100e0c0705038581c3c0e09bb0edd85eec10f6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x412b059e90dcc2e120b0904d882dc483561615057983394b916588aa0d5c7c2411121fe5040a932ac19120a6930c59da2c2d46640b0f218250cf2560b490af28293411de34d33655ce98cd7e94cab8f84822243fca0a5d0ae99e4ac1692162904a487b2c139615cb05268222c15161e8b0f95829ac3ed60aeb0aed835ac2d16086b04ad82a8c2d4617730f21832f43e7a094333858207c1a2a7f23064283012f2571dd32c95c281c3c0e17bb053d8e3643e2e75f0a095c7c243fca67631812998ac12920ce53d15598ae3e120c8925f15e8ae3e120949044e94d8cfe15722b860087c2411121fe50ee987adc2f6e092d0bb287c4ce49617090584826c416e246cb34e599d8c12921629044e82d24b0ca080706038581c3c0e0a4d0f61826ec3b76087b053d8305c3df60ca70ff387c9c3e2e1ff1047a826cc2d4209a10b718df4c3d1969cbb36585a8c408e15db05ed8222c3d161fab04b5832acfe463a93060259b2e3c8632faa365c7c243fca0a5d2e25834543e9208c924659132c11160a6b0aed85a8c197a1f3d06429462a89971e1b0fba82934d0e61fb6a465c200414ba7d4b05518d61c2bb61ddb044582a2c12d61e1b0b2d82c6c148a1f7505ee879642b020a4d0fdb85b5417e97d4b84008297413860bdd0b2d8796c12b60d5b05ad8222c15161e8b04c58762c1a36159b048d82a6c2b161f75052687edc17ea0cd50b6a82b342b021f352ba95c92e2cba15fb21b9826ec2fba5072ae25c7c243fca0a5d3cc590f4c3d2a16c90f52856941392538b055185a8c13860bdd0b2d8256c11161e8b0b158346c11b6091b0fa187dd417ea5bf90b6a83262a7170a5d0aed82f6c11161e8b0f858596c19562a9d05ee87e6413b1798b859e90dcc2e1209b13b459462e3ce216b6b0c5c7c243fca17db3fb18262c2d922da2bb45c7f9414ba1ea50f4a85bac13d60a8b04c5859ac2fb616a3065e87cf419095c8b8ff28574c2eca0af3055182934fec60d11040f5622e15462d1504a45222e3fb60ca90ec582d2c783a1e30bf85c297417ba165b04458592c3e565b0ab385c7f943d2a67d505d256c2e3cb60b5b05458762c1656158b2185d7fd4b4a57d0b8f8587b2c6812302532da5d42e3fca08791f1085f0c11ca3ac906a68576c2fb6088b04c58212c3d56165b0fad827ac3e120a5d320582f7416265363044e8252484161eb73105c2964dfc5420b8ff28c0944e721e950ff78569414b22292b205c7f9414ba1e5d059e90dcc2e120b0905b883534d5e60ab70ed785d943e261ecd0f38856bca3e663f304458576c2d461e4329f9c293410dd63f38f8487b2c3f960beb044d8266c604a09490566822742d521ead0f2882934f4a61eb4a8f9c7c243fca0c89053487a9483c61e95057587bac11161e8b0f85832accfa96af38ff287ffc7c4217c304728eb24449215db05ed85f6c11161e8b04c587f2c3d560bab04b58226c13360c5b0fcd827ac3d9a0acd39b989ce4604a43630f3687a54a4265b3d0ad28984c3d6973738f5b87c4c2b320a44a1b9c22242cba1dd30afd82fec3ff609bb0bdd829ec100e0d67048b8799c3c2e0b49069e826cc2b3a326f3c025b9ce10021f09065882ac42d621eb10f0085c0415121589253191b0cc70562739700909ce122e0b170f8b826ec2f760a7b0afd8781c88e7170904448b74cd30168738f2182b54d0517073aba08e612a0e767010bf38594a80e71e4d06a6829343b2e1ed72ba095ece1696282d0ec58270c3fb60aa2b5d9c222c12d6165b181982912c76708010ac293acc19020a812ad9536ce7c4225051e49556ce14ba0d4d0ecb946cc17ba165b04458592cdd6551b384e182a8c3fb61d8b05a59bace3c9a5740a759c20042c1a6c9332e99c4cc85ea463d0f29835343e6e1db70f26829342f6e1fb73f998270c1626173505518d61c777615db154e8222c3cea1f5b0b6a96fd42df97f338400829742ba60bdd3a809e9142cb61e5b06ad8aa7411160a8b04c587cac3fd615db05958566c153609d90551825642e420cf30f5685ab43cea09cd05665c4ce102a284d1aa6820e49c661f370ffc8563a9c670815052e99d8c87a663d30ffc9f0cc17ba165b04458576cc46716a30526997c2f86709c305518576c3bb6088b054587aac3c361dab05ec87dd43e121fe53be98305419ca09490526997c479761fb6bbe9c7c243fca5363044e825242b4a1e950fa4823249d3232fab1e9c3534156d43d3852e82bac13d6088b04c58596c2fb63232b2e9c200414ba555305aa87d543bba1f01066e85ebc89a66ed3181296b4adda71ecb04e58222c151615db0acd95d4c15455ad38ff282054a1a60b2f0bfc90bd4a4a60aa50f2687a547e3a0aeb04ac8222c1a5544d38ae9823cc15e616f30551895043d5950d3bda995d4c154615db0445834ac12b21e4d1f8e55d4e2ba61773067987ab2f6a71fe504cd8766c1116098b0f9582bac2bb6172b0f4a85a8c12b21e390b6c5554e14ba15d33cc982bcc13864c5333b182f74604a165b0f2d82d6c11160a8b0ec58592c3e560b2b0ac59694af4a7664504375694e1002279f1e0e8b37412b15253840a85b9497ea095505848df643f8d4c5384008205414ba16e90f748563c2dca70531ed18c092e0a71fe521c990bd43c9a0a4d06a785d3c6dc61f61065588e343d1639630f7585eec3d2a0bfb055292fd416114393840a85fe4131e36e3065587a2c17b616a30ba18a262f3270801052e82a8c2bb60bdb0fed8222c3d161d8b0f658596c19560b4b181293f8c3e120a5d05ee82c4c85265865044e96f8c129142938ff283394b7c64e62b649c7f947c4217c304728576c3bb617db0fed8d61c11160a8b04c58762c10961ecb0fe587aac1756165b0fad95f8c163609eb05a59084c604a1e953709820043e121fe5040a94b8c86c6171d0ad285b243bb216311162859442b021f81142085eec110e50230f728e572dc2708010f84829741aaa1755290982524139216c905fa9c84e149a175ea909c227416a216a8a109de11414ba0bdd040082054a5c6) (ReplayFast.packedGroup 6 0x17ef0bb29191c2f5e62732b638a1342ff20b2f390993b1e16221743341455b1e1112165d217a918f43c9a0d4d06af876dca18e30253863858a416920c0705039e4ac3b7617bb0bee87f9c68de1653054e9a68ae18f5d4730635431eea8e1ecab063c7c243fca1e95057585bac13d6088b05458262c10961ecb066d8352c2fb6496304a485a8c1a2209110fa15751e3fca0d1522a39d51e11161feb0fb0879d28a8f1f090ff28574c3d961fab04b5932ec12920aa30f5285dcc180a7f2305b882c24125a724aa323c7c243fca3e210aed85f6c3fb6088b04c58762c3d961eab04f582d2c1a9a1db7181287a54e3760b5104a4856943bb215991cd15811e10021f090ff28205414ba407331399b9ccb7561795203d85d24f1f64d071f1085f0c11ca3ac90aed8776c2fb60949044582a2c13161eab0fd5825ac2cb61f4b0b35827aca10e0bdd364387a5412524db31189877641072094327fd8566448260b6f16899810c2e0a1f631f228790417616c87b38387c4c3e121fe52c32832a43e524db33f91877642d4a0c04a843c7c243fca53070f4a99c1c2e260a592c32832a4462567078ff2820543d6e08050f1793fec2d4a0b6ea983c7c2414ba0d290494955c419fa2312a683c7c243fca0815207d8d5341292083906729e7ec87a64ffb2a7d85a9477c61e95069483064af360801052e9001c11161f2b0ad58236c2bb615d91b7182a8c2d460a210fcc85d0c17ba1e5b04ad82d6c15161e8b0ec587b6c1356158b14dd8956a800f0a5d0b2d82f742e265144a7fdc30043ba608710b84857ec3bf609bb0edd8791c122e0b7b068385d1c3c0a09b30b428587414520d4d05268570410a179fb8ee98250c2d4615db0eed8222c15161eab0ed582f648f0654fb043885c242bf61dfb04dd876ec3c8e0917068385d1c3c0a09b30b428587410320a29060887ce2a9f708150b5b87fe42b5d78fb8f8487f94a4f640fb18128252419ca4f7aa07dc7b2ccec6088b0aed97aea9ef7417b33b1930ecc2f61f13040087c2492f609c305518d61cb0ca15db0fed832a43e52088b0ec5825ac16960a450f18858c43cb229baa4bdc297417ba6e3b0b2d585ee149a723aa0bdc29743cba6ebb0b518576c17b61fdb044587a2c3b161f0b0695832ac1696430aa93dc7c243fca3e2104728eb242bb617db0fed8c0941292088b04c58762c16a21eab04f582d2ce3761e94a03dc20043e121fe53aad83534c7b64f3b379d906ec7c423ac91f648576c2fb61fdb18128222c13161d8b0f55827ac16961e9538dd82d4412a209490ac0829847ac171bba6d9858c414721dd8a0ddd52ecf5765ebb8b519baee12861e433b5dc2934102a08af0bfc821baf57715db05ed87f6c11161e8b0ec587c2c3d960cab05a59b2ee604a5ff4a65dc7c24c3160948aa5dc20542e3e1daf0bfc878bc128616190b518811c17b63c1d0f45832ac77016f3bb87587f929e771f090ff299d8c87a63025259d83394add60948a59dc222414ba15d30ee9950ec9876162905a48201c3c0e0a4d04dd829ec2cce1f1704d99c8ecf4760aa306798270cef4a0bdd371dc222c16b6164b0f958762c2b165ff4bd1dc576c111677a50b8e8bcf2e47708150ed78207c2ff21e2f0ba1983c45ec94c3b8f849bbac1291543b8f84829742ba63e21139c8576c1116096b0b2d9de9417ba171d0fb999f6c2c5209490f26917aacfb750230bdd82fec16120b710f2687fbc14b20a44b1eddeb6c3e121fe5052e87adc16ee17650b099db6c7c4217c30aed961941116084b04b58596c3eb60bdd052c829143e526fe2bb6dcd5341072623329c592512f5b708010ff2829743cba0d4d0f5b85d949eb6354d04a185a8c408e16190aed8776c17b6088b054587a2c3d561dab065582f643e7215d91b718210447c54f5b9f1085f0c2bb60bdb044587a2c3f560d3b0f5b82ddc2c26175325b89619416c60c0505968b78aeab71fe50f269e86cd0b60b3d21b982c2416e2746b0b149596c7c4208e50aed8222c12d60d4d39b95596e3e121fe522358d534128616a30aed8776c2fb6088b05458262c3d961eab0ed5827ac12920bd90ad287a543e9208b8b42dc7c243fca081533b190f4cae36162904a491e6c9b3617652bcdc7adc3ff21daea3cdc29747c4217c30aed8222c1096165b0fad82f741a9a1eb70f899882a9b371f090ff28d5342b4a1e950fa496a6c2bb61ddb05ed8222c15161e8b0f8587aac3b560cab05ec8920481361daf29c587ebab5370a5d055185a8c1386174305ee8596c3cb6095b05ad8222c15161e8b0ec587cac2b5608db0f6d826ac2b16255b31e99026e102a1ff90f5b85edc553a0a1917b655c6e111208150b2e82d24100e0c0705038581c149a09bb0edd85eec10f615fb047d8329c3bce1fe70f9382c2411ea746b0bee8d1bc2ca609ad054e82fc41a9a1eb70bdb997aca71617f932f885a8af4371f09044487f942cba08313e7599d8c87a6302522f5825242c520ce505a48201c180e0a070b038293413761dbb0bdd821ec2bf608fb06538779c3fce1f270584823d4e8d617dd1a378204c2ca609ad054e82fc4cbd608793f858270c15463587244596192cbd70923149a517ae3e121fe5064495bac3d2a1ea50ad29bbac4e721fef0acc8f872ddd70a5d20f19862c646556eb8ff2820542ba61765047282bcc3b5e0aa30bfc9fd8c12221e2ebe75c7f94167a43730b8482c2413620b713a35858a4fad60a6928759c3ae11ca446aa875dda2cf6d63e21139c8576c3fde088b0f8987eac12d60c053f915edae102a618b0b518790c1286436b0bfc94fca86d70a4d04575f5ae3e121fe5040a829742ba609490f658272c2b963ac9044582a2c3d16446b0f95829ac3ed60aeb0aed835ac2d16086b04ad82a8c2d461773065e87cf41286670b068a83214180a7f230ed785fe43c5d746b84448774cb2560b48a235c7f94102a15d3060a85d9415e61daf055185fe42bb61ddb0f178222c151609430b0c87aac3b562e52add5c7c243fca15d3217a918f43ca61e4d3a8583534e456)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b0f458596c2e760bdb1e195f83e10020d7504ba857546e49760fa8db9483aac1f0801052e835d412ea0ad50b6a93fda941f204706a19f03aa41f0a5d235b9169c17b97c0f8ae985a2cf48a35870f458270c474d640f852e8574c3fd60c1b1ddd8222c3d16165b0b9d82f6cffef16a30f218350c6a354ff7859a95fdaefef42f5231e55fde1a6a3640b3fbdc024169147f7840087c243fca1fff064082a0417c217e10ff082044149217d70b0082c043bf262f6b2fbc29742ba60bdd0bbe8270c748a1e74b8fbc350caf6608b2b0fbc592c12960b4b10da8222c3d161d8b0b2d8306c3fb631c6bd7bc29742ba61e5d0f9e8208c2ee61752b17bdd3dc1a9a1d970fb096812d9ef088b0b9d8e292e9ef1fe5052e9d1dc112a0ac50f62935dc3cba477711ac8765c4f2e16a30eed82a2c16361f4d16428cd643dad4777852e8592c129621b5044587a2c197a16430695832ac3db23c9304ac535de14ba15d306a68765c46b2164b0f258252c169621b5044582a2c3d161d8b0b2d85cec3c560cab0fed82f74154609c30fbe822cc3db20b43064c549de14ba15db05ed8222c3d16165b060d8bc1ae8ef68771c5285cec1116164b11ac8e612d0ef7bb72bdb9c1de2c96094b05a58222c3d161d8b0b2d832ac3fb6376cabdbc8d64590a1d96a3dbc2d343dad7bb7852e85ed4a16e55b7065e8790c2bb21ed7065587a2c129657410fa68765aab6f16a310da8776cae820a8b0ecb82c6c66b23b96a8dbc29749d6e16a31f8282f6c3d7a2844a75bc2974117a0cbd1efc835d28d6f0a5d255b85df43efa26d8a55bc297415463bbb05ed825d43d160afd17ec5b2de14ba16a317a28576c17b6088b0f458596c19560bdd057e82762a16f65373f9b968dc15457f37852e8574c2efa1f7d04e1827643e5608ab065585aac11160a8b0f458762c2e761deb05ed8586c116616a30f3a8350ccacd6537852e82f742cb6088b0b259c1ca926f0a5d0ae987df413860b7d04ec87cac1556088b04c585cec167608b30ed985d4ab46f1fdb0ec582d2ce0e572378b5182a8cedce0b43067988772b86f7767261b5b0de149a16bea61bc20043e121fe5052e8574c3ffe40d7044082f8410220a490b1b85804160216890ec491b5c2d460aa33b7382d0c460a0bdd0b2d8796c12b60d5b044582a2c3d16098b0b25820ac3e560aeb0595835ac11760c6b2ba0827642bb208b304ac830643c7217730579830143d2a08450478879a28daf1fe5052e87ffc2bb61ddb05ed8222c15161e8b0b2d877ac10b60cab060d82f7413b20afd0f3a9959c19ea4e99066a9f29c3b4a17eca06bc7ffcf02e7e57067f9e25c2d460aa305a185d0cfcae0801052e87ffc3b3e6356a9abc293413ad6357bb7388c14615a0bdd0b2d8796c8b4e088b054587cac2bd61feb0595827642bb24a97050c9885c12b17e57852e8574cf02e42970ad18768c1a6608dd061997a5c13b215d9050c9715c90ae1dbea12bc300419c25696ae2bc20042e8616a30aed8222c3e16099b0ac082c842e421eaca42bc33d43e9a097739cb8576c17b61fdb044587a2c3b161f0b0f65834ac59720b4b254b8c094b4a57397840085a8c154609393ccb856043e16168b044587a2c2c9615cb3d7c5e65e1002092105188592c11161e1b0b8d85b6c2eea5866af4bc32ac3d160bdb3f7485a8aad2f16e10bc059a5e3fca0c190b5285764e3ea1704a54bc200413b215d90bcc8c432852f0a5d3c4b85a8c1546489722d382f7469361f7d1d6c5e25e14ba15db22b3884e2912f1f09052e8574c2d460aa30ba19045cedce1f7d0bbe824942e4a1e8905c4827643e5608ab065585aac11160a8b0f458762c2cb61dab0ef5830ac2c3652e70f3a87ffc10da1e690bd682f5414322a9ea08bc200414ba0bdd0b2d82d6c11161d8b0f95857ac3fd6158b04ec8576414321581310bc5c843cea17ad05ea5705e102a54170b8f85f143bdd5417840a82094144a0b6ebc0bc20043e1215d3055885ac43d620849064785c04cbce165b0f2d8256c561a088b054587a2c3e5615db0595835ac117609d90b5182a8cedce0b4304ac8b4842ee67f22b2f3c297417ba76e70aed82f6c11161e8b04cd832ac13b20cfd057e87ab2ddcf2d2105b99298aedcf0a5d0ae985a8c15460b430fbe8270c76294ae78efe8778c5cc552e7852e82f748ace16a3055182d0c99cf1f090ff2829742ba60bdd04e187df413b21f2b06558222c3d16173b0f75822cc124a0d250f4a5dd9e3e120a5d0ae987ffc19da1eed0aeb8583c3f7e1e7f0fe9828ccbcce0bdd22b385a8c2e865567852682afacacf1ecd05ea5159e100215db05ed8222c3d161f0b0655827642bb2085918865799e10020a5d0b2d8796c16b6088b05458762c3e560d1b046d8576c3e361edb0ac5827642bb216a3055187df4b0ce1581050c9419c3e8558678400824842e421d9917715419e10021f4104a082fd2ff4f09430b0c8e762df4f08150fb08aa7410ee1f0b0ac5820143ff2088b0ec5832bc18de15db05ad85a8c1546094311a85369e1a6a6fa504ba8fd142e3545a784008596c16b6088b0ec587cac3fd6158b04ec9fa9e12ea6ec115c65ba9e3da666a704e95da9e3da66aa704e959a9e2cba1dd30b498264c82796aa78b2e8774c13c616e3069e82a4c13657ca7840087c2415020be10ff0820dc2c6e16570f6b85d0c117215ab0ed58222c1516165b0eed8ced42d456f278aed82f6c11161e8b0b2d832acec697b278b5182a8c1a865e88a593c7f94192a2279168a82a8a864f1f090ff28574c3ec21e750ff58206c1836161b1ddd8222c15161e8b0ec585dcc3d96096b04758252c3dd616ab04a48c0943c621e950aec82ca4174a0d053f915c89e2cb60b5b04458762c2c961f2b0ac59b2ea984f08890ee982d243c0e0a7b0f8b826cc2dc6081d04165c09e182e1e1704dd829ec3d7608070ffd90d029f8f0a5d389e95f1e13b2303323e3c200413b23805329e5af1e3d96676304458790c604563c7840087f94102a0a5d30238355416aa17550fab877dc16ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e8f0f108f28c3d9571bf85269fafc2ebd61bf84448281ccfed7ebfb15f9e112bd7f1dd30f3382c5c7e7976bf8f8487b2c1396088b05458592c19960c4b0f189e97c2c1162bf8f268357c3ec21fe5239f822543c9a0d5f0f81895b49d8e1feb040d8306c2c36088b054587a2c3b161ecb0695878ac129616ab2a1f9357a8e7f4b3f0f658222c3fd67d3ea59fc5834ba7e094b0f458306cfa7f256d12c2574fe3e1215d30f18824c4a87e0b1106888252411521e4d06af8fc743e061e750ff58eeec11160d2b0b6d85cec12b208231c5282f4c864d5a3f8b338799c137617bb040382fec931d423f840087c243c6209310f08834445dd9543f8f848ad845a320930bc1fd00fc2bb1583fb89e827648fbe15d8b81fd494c3d6d503f8f0c994f2c07f08cd0f3b500fe10020a5d049897fd4cfaa5a5304a087974193147df8400858243c120b2105a085602e7bf08010ff282974e1be71df044a82a54714a173b044587cac3fd669df146998c7ad3bf080127f182972e3bf41df318f87d846f7941df840087f9414ba15d306aa82d543eaa16750efc87fac18363bbb044587a2c1336173b05ed90d7c2d455cdf8fff8313c3e3e631f0ecf5537e3fca1fff068787b3c3dbe2a9d0efc9283ae1bf08010ff2829748abe0d5505aa87d543e3e08df06ba87fac1116099b0b9d8e2943bf215d317a28eeec86bf0d430459833cc2ee61f2ca6afc7f94158a1ec504ac9b3ba8abf0801052e87ffcfb3e16e90f7485ddc189e08cf0f6782b743fca0d4d0f9b82fe488be5a5f0f6c5e97e16520cd0ad2fc7cac195616ab044587a2c3b161ecb04a582f6c2c363025049885a8c13ea0d74a22fc7c243fca0c0b0b4a8e2942e761f3b065d8222c15161d8b0b2587fac2bb61edb0ee5824c43c620d750688827d4129208a30ba88ad8410457d9f8ff287ffcc63e0d0f0ecf87efcc33e0ad506ba87fac1116173b1c52877e4cf1d619fbd4f87f943bf2589f32078222c1aea729f0aed96624813d7a9f8ff28302c14160a9539e75ca7e14ba0d7504ba9583ce13e16f50fba8222c123615db0f4585c8c12b63974ac4fc5cec714a640f384fc35d412ea16d52f975027e10021fe50efc9387c941e08950f629903c1aea09750b6a97cbc2b02088b0b909aa3ac63f1f090ff28574cbcde0ced057685bb43dda1f3305eb8583c121e159f056f826242f12681f044a82a54c83e541f270fc200414ba45a705ee9df3c3fd6081b0b0d8222c15161d8b0f8582c6c2d5609d90aec82164a0ce1580aa0fc7d847109641f856a8dc1464823bdb068d5a07e3fca553d0efc9dfbc3c860ad51b8285a8cdfdf2a9d197c8576aefdf0a5d32f787684df4e2a9d0f858322c2b164971044582a2c3b1615db0acd82d6c15460bdd0bbe87cb2cbdf1fe53cb79cdbc3e2a1ec53bb7820e4710a0801267787fac10360c1b0b0d913bc11160a8b0f458762c10961e2b04a585aac92c61e310f088334412426cef864c87b6299df2b1b06ba825d419aa496ea277c7fac10360c1b044582a2c3d161f0b0f658596c19b6094b05ed8c78470c1776f86579f2142e8617110b518bd142bb6088b2f975cdbe3fca0a5d0efc9169c17ba77cf060d8586c3d161d8b05ed85aacf679796f852e9369c41b6560ea4b7d7cbc111615db144d85a8a82df15fb0f039263abcdf30b9040087c243fca081522d7822c419620ab10b5887ac410921f970fbb827dc17ee1e0f0f8782a3c3c020a890ac4823a4a75e1da13fd78202c2c1608950f4785894f91d7fafb3c79903ca4ee15d30b5182a8c1a8623c71a4d8b4843cb60cf30bb988832a75f1fe5040a94e3c118a1625061287a3c15ee160b3b9e88c3a8b5f49af34d787d84510969afa5078aa72935f08013d1799e3c8f1e56af25079903c1aea09750b6a8c832ad5f08010f84829742ba60d250b9282e242c66572f06ba825d42daa5f2f04458576c2d460aa31a4d85df43cb60b5b05458762c2f561edb0ac58208c500a1580af97c200414ba1f0b0b2d91a3aae5f08010ff2829743ffe1feb040d8306c2c36088b054587a2c3b1608cb04cd8316c2cb61e2b05ed85aac193a0bdd0b5182a8c2e86177d05be87df413b21ed90ee282b143d8a0c99050085bc42d597a2f840087f9414ba0c0b05058582c112a169529a79cf3c8b4e0bdd3be787fac1836161b044587a2c3b161f0b04a585aac13b215d9042c85604128209312ce75df3e10020a5d06ba825d42daa08b5057e8f1b42b0173cf8400829742ba608b3250785cec1176088b0f4587fac12b60d753347825d2b39f0815052e878942eae15f70b278227c133e1f9f052f8797c136e45a7067487db42c4a0bdd2e6787fe4463a0baf0ba19159c46a208a2ae67ca1ec102a0a5d0ff58306c2c36088b0f458762c3e160bdb0b559d8d413b2176f164687df43f320baf045182fbc2e86092f0bd28bc042f760bbb212b8d602a69f0801052e879743c860ad53a27835d43fd6081b060d8586c11160a8b0f458762c3e160d2b04cd8596c2db60a3b0fc582c6c17b616ab0451827648f8e15d91c028b234192609590b0c9e23c10460b210b90878342d59744f840087f94cf1e0d750b4a87fac1836088b0f4587c2c2db6094b05ed824c43c6208a30f088f67c2b01678f856a8c2128f1f0a5d2b0787fac58a60c1aa5c7c20ac15d63a12a9c7c35b49705638f867d82bec137617bb040382fec88e5758f8bd387e9c13761dbb0f5d8201c3bf6618ea4c7c35b488e5718f8b049fa3c3c11618f8600991c411117e8f840087c242b621db11a7c5da3e103a16e30f1659a3e2daa468f85ee822d42b015a8f869085602d51f162b0f958576c3db216a30ba183262f91f08010f84832c4156216b10f58856248e1d448f866a835d2f11f1f090f218c90466b21ec904485423e149a0a0eb047d343c604a1ecb0ae58222c3d161feb0aed8256cc2d1470fa18787a3c3eda660321019b2dc478e0d43377350c3e3fca160b28db91adc4cdd4d0fb0fb878c2ea1f450f2a87d62e42c862046a287c81e4fc1d790f8ff58306c7776) (ReplayFast.packedGroup 6 0x1f057d10b5903ac431fe5058a87a9415466a050f3c8208bf4431f09066482ec58c820c90f510c7c243fca098d621082c542d2ad6416a1087cac11560cab044582a2c3d16166b04a585c143e0a09310f1887864199229ecea10e9084ef0994218f95ad5041955a421e5e08200388431fe567e083454604a0a690f658222c2c96174b0f95829ac2d3608db0aed85764ccfe1f050b518786414620bb10fa1857d413ea15cce7e0f59048b4edbc13822822ac19565a5f054587a2c19b60bdb0fa185a8bb78308010500b4f04b4becbc184ec999fc2e4229390f1874f06100215811dee82a8c2d461f43046d8336c11160a8b0b6d8792cffe9cdc1a5078cbeb1b831fe504e2996fced7e718ecae0e95046649e5c18f858562c11161d8b0ff58576c16b66168cce0c793448e9e9c18ae99283d0382088b0b258576c847e16a30ee59af1c1a863e78c0e0c7b2c2e76d340df60c7934169ddec18ac58d61caa1eba80d760c7934149a17b7724087edb6d8330250f658572c3b96088b0f458762c2bb6095b065d8a7ab3583a10105517ab06153e5cdf0b4f72b06149ad4c0c560c2224102a17a504aa857942dca0b490f02835c43d09fcc1852e82f74be5e0afd18e47b30614ba5e6705ee7330614ba0b7d067e945b41545d4c1e740878fb29831feb050d8586c1116098b0ec587c2d0d01d8c1860082b05fb01e8c1840087c24109a608f105c987dca2063ff50498832247ac20cc975408863c3c4215810668991141915cf4186a096a3b1e831ecb0ae58222c3d161f2b73a0c256d9281a7419812908fb8e831f0904a4828447ac20c3105c683343d68308010f8482c842b0209413d2f830c3a68315d3211f9c7dc4369a341840087c242c960ccb0498878c43c1216090664879043c420b2913c46d50611161e8b0f658252c847da5418aed87f6c11161d8b05a59befbb2830b8d0fa88cce43c61a941846687fdb928357c7052e6250613b215d90bcc87e64ddf191418aed82f6c11161e8b0b2d832ac7919be41bfd39e25bbc8315db05ed8222c3d161f0b0b2d832ad6c83713d1e46759063c9a1f3ecb20c7ffd10820d4d067f719062f1a448ec320c20043d9615cb044587a2c3e561feb0b459bb0501021580d920c2224102a0a0705a4b71043dca09f11cb187a4c9961dc41840a85e94a3e9ec418ff28205417f617090584826c416e29841068f8211412ca0c150f82857bc2f4a6caacc20cd604a4a615ef055287c1310831fff77c0835343efdd041862a8b804122e0b170f8b826ec2f760a7b20b777e07970215d8cfc0dbb045971ef818fff835342fae1d9f0fdfb4e036f03161f0b7782db43ce25a030ef18ee3c2e120c350ec99df0b37030bbd3be17ae0614461dfd0f7c72e06a07e09d8c5c0c2224161242f5504074e063ffe164d0f5fb02042f1a54dec1c0c59343d7dfd818b60826137b036dbf04aa77606111208150ee99b6fc12aa0c65053282d241366179d0b1182ea43fe61ef91bfe8791463a5d9818444820543d7615bb05dd826ec3b7617bb067d82f1c148e0a070f9887a44169215e51cb1825542c460ab90b7c73a062bae0abf0bc698c7b6d030c010450832843e89e681fa40820534d0308150b12834230d0316cb0b55960fb75031d8b0ae189c3335033fd30bff7aa0610020a5d0ec69e43df102750f2bfb825d3250347f70bc687b5b450308010b2d82d6c11161d8b0f958562c7171ec818fb687a3b590308150ffc8e28c2b1df48184329781369030c011e69822232903166505147920619eac080d240c20542dca0d44c240c76ec142df8818ec69e43d0101d8818ff285a54714a173b045d8222c3d160ccb0f9585a2cb07de0818ac69ec9b410309a905a4702062f1a70dec040c7634166a0974df80c5e046f02097acf80c29743e16158b04458762c3e560b5b0aec8276412323032d380c576c17b6088b0f458596c19569b01964689e7bd603b10140806ac0611161e8b0b2d85cec17b67ff7055164c0614bad9015a80a34043e5608ab044582a2c2cb6166b05ee824642e098d0184ec85e64ef09b501852e87c2c2b16088b0ec587cac2bb60b5b129685763b2033c1d05d087c2cddf2088b053585c13e203302534bf6c40666723ac95400989fc7eb9a1018b2d85cec786581018ff28582c178a4b7f6e008c09412621e313effa18042bb60bdb044587a2c3e160cab51006180614ba0aa30b51924dc615aa2010f9582aac1116098b0b2d85b6c16767af705ee6880610023b813b90bf006128209210ac0770063d9615cb0ee58222c3d161d8b0f958576c2d16095b065db100348031d83136671006714a0aa30b518297472da3d6d13cf7a0062f7a1fb8d400cf0742b16241d1f647c0062d46b001a7ff8574ba00333395000878c3c00372ff3bff680063e122b6104a8991fc7e1a3ac93a3f53ffee5fe2144bbffc574c2c9621b5044582d0c43455bff8b2e85d9c2c2e3e5f249e8564c631a09d2beffc200414ba537f25bf949fc12621e31207f85d441aa2647f1f8695bfc2b863c3305ee8c2b417b615810f45832ac700956ff840082a8c6b0e0bdb0ac087a2c12823384b97fc2974154616a304e188232f9ff08bb065d87a2c3b16168b0ee5969fac9ff1f090ff28574c154616a30b1c834e4127235a30f4a503fe2e761f3b045d8222c15161e8b0b1587cac1656168b04ad8fc34f07d4b7f8b259b3dce0ed537fb4bf8e2942e7608bb065d8222c3d161d8b0b2585a2c3b96797f8498969fc3c61697fb83b824c43c627e7f1f869fe9ca5cd7e7f84ad82d6c3d161d8b0ae58562cb4fd667f84008276412427784ad3fc20043e1209110b088bbb2a4ff1e31313fc7c2456c20951323f8fc346d1a747f96c28f5841291647f840087c2412b60b5b0f458762c2b96158b04a48f5842b017fbf8b088e9b2bf7f0b291a365befe12621e3104888584453d967bfbddf85c0c185d7bbfb31e8fc32b77f165d0ee98278c2dc63e14a9dfc774c13a61ed30b7188c92bb7f0c3504165b6fe102a1dd306858782c136565bf8400878242c12)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac616f709daebb6a393514da8ccce47d923ac9154ea450588220d4d05268bb1326a30d4d41a88aa743ec2cdc0c1a8d2dfd84a2081566a88589416ee0a4d460873546efee42f56aa8a2944156dd5518526a29443f6e8191065b824b4111208155728857ec17f609bb0bdd8201c3d0e0c470b4bac9041692724b0af285f447216159d0f788588c63a61ff2d728c29742ba60b090b8482dc43ce216b7379385a8c154666cb06a1aa9441166173b79088dcab54a30b7331d99811b14a3ac616f70b7004604a40ff0f188594504a1c251d5088297304a39d910ac29b2ec3e560cab044587a2c3dd60bdb055187b0c125a0a4d0457821bd57220b090b84859c43ce208ef442885eec162e9790c428c30043fca08150ae982eec13f62dd324c785e049ae20c070fe0876edabc20a4705b287be447021de531e3822cb2f230a0704438591c3f8e099745c09863dbb0215bb0edd8261b57230889040a857ece49609bb04ce87794100e17070f438311c2d2e0b4914ae9f7d33b230a4d04578207d648217bb3b587d64722823a78dac8c78fc167e0d4d52c87964614a21f30d2c8c5edc131aa2e15df07e646171a80e150088f075d8c2abe0d4c8f704563220b61047090fe36323e1910436831b4197de1918f29afa4410da0a9ec0c8c5d0d7c8216a2df48c263410021f090ff28574c10da1e3f059f92dfdb622b5017b889fe9c3e5ef4910f95832ac1556088b0f458262c3d96173b0f7582f6c2d96227905518a4841a9a08b30bdb82bcc12621e310f4a85b24bc7a5fbf14f67d24610020815052e8576413b247c71c0282064197a09190ff7856042d465c170fb787664164215db05ed85e943f5e088b0f4585fe42dca1ecb05658911444f20c0904d88778c1309f711852eb484417ba15d904ec8256c3d1615cb113ca9c8487f1db11852e879759a220aa325938d61c2bb61ddb05edb79057c82088b054587a2c1a56165b0f15832ac2bb2403f21fc734463e121fe5052e8574c3efa1dc304e1827643e560cab05558222c3d16098b0f8587b2c19d6165b0f7582f6c2d962279267385a8c1a861fb32de087a542f6e09310f18822a415ca246d2f1e7d84610020a5d0fbe82bf410b235871ddd879d43e821580dd08c297413b23a930fbebb30354231f0b1ac38c2b5e423088b0fbe88723a4230a5d0f95832ac11161e8b0b2d82f6c598a0bdcee08c21b43e7d9c118f378d24457122b6112ac630462f7e57f55a08d283c783adee0ca08c5765b02209d8d208cf0754e81c4118b518f8843c860d432a32760461002453d052e7a046df461fe4d408f41041029c8119824833431023279f53908576360230d4d0404b2e84131ac010d008f7b0414b9c0118ff28574d9fc20b330b99859dc17f2d8612d6473f866172fce117378ca154fc1d7e18677879c5e5c21708d3f0e2b850fc1c7e184d887c130fc330c55760aef87bdc299c0edf0f178501c2b6c155f0c200414bad9410f18835442ea2647f6af08222c2bb60aa31e198570c3e760cbb05ee82a2c3b16550f06258772d7dc1d5e1840087c2c10961ecb5f707178610021fe5050585a54714a58b96ca085cec3e760cbb044582a2c3b16164b06258772c3c620d510ba8afb878e821580ef70c7f94941ea6e10b4a8e2942e760cbb04458762c2c961dcb211f69b862ba6e9c1181287b2c3b966bc704458762c2bb60cbb136962b86618aa2e0f970c22242bf609bb0403b71041691a2e1cce09283c783a4944fe70c5ed5a1c21f617240b2b0453521fe55270b970571c2760f4a70c7c54158acf60d270c7f94112a16955ab0b638371c30a4d0b4f763863fca16951c5285cec1176088b0f4585a2ddec1d0e184db82cdc10eeaec166e08aa7301c3164b05a58222c3b161fdb4d607bd862c961feb6eb073d8610020a5d68009823cc3eedd610ff58206c1836161b1ddd8222c15161e8b0ec5834ac2cb61e2b05ed85aac2d46fd610f2e832f43db2092104ac7f58614ba2d6d2650775861aeaaaa104ba7b5862ba64b7f5880822cca6fe40fedab0c20043e121e89756082a7c19ea45a76d30b998411161f0b6790a4984195616ab0f458762c1296161b0498835041ae9c161df308576c65f2a700df30c5a8c15461e4311a88596d4502088b0f088592c3e563eb10518799862f16164b0f9587fac12626ec1064876986759a92610f858222c3e561feb0aec825d42c32fcc0c930c20059e421581065585aac3d161d8b04a58586c7b39ec61ee008c09358c3f4611e0eb7005e201f4618f8585a2c2b162047044587a2c3b1615db045d82d6d6001d861852e8574c3b060b830b87859dc114615db05ed87f6c77ba088b0f458762c2cc21ecb060d82d2c5e4e0d74d7d0c9ce43ec2dc0118129d83c96fe537f207f8e2934f43081504f887b941289fba18b9d822ec11161e8b0f9585a2dce81cba18ff2829742ba609a30ad18768c17461e330499834cc191e0d5d046e85f4c1866097705fcb9a843e2a089504c687f954d421ec56b20820046c925a5f4ae0b0685e5421e8b04958306c1aea09750b6a85604193217210f6c706863e160c8b0b458222c15161e8b0b2587fac2bb61edb0ae5824c43c62c6a106ba79a87a942a6a18fb0b59038d431f092a1f8344413ea0949045185d441045aaa18400824c59e821e30f950c20041496094b0ae582b6c13b60bdb0498878c462a2423f2d3f87d0c11463d9f041185604ab6ac740ea50f9485f642b8a10fc6821343b7e0b4d0f9f6e2863fca9f210b4a8c0943d9609cb0ae58222c15161e8b0f9587fac2bb61edb0551b59050c829f81041167c87ac82cf214a108d9239e4308010aec827654e42094b0f458306cfd4da7218400824c5f8021e30fd90c20043e121f0b064585a2c11160a8b0f458592c2c561f2b0595835ac2b9615d904ec8c094131a09310f188250412420c9914d69fefc12b20b29045482113ca430801048299a5dd4421f0b064585a2c11160a8b0f4585e2c2c96174b0f95829ac3fd615db0f6d8572c2bb209d9181287864131a09310f1882485ac42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffb04dd876ec2f760a7b04d38359c2d2e1fa72f5f8785c2d9a0be51d12a57c42d1a0d3d054987fcb69130c01040a8774c2ce21e7168048328415421f21778482f94175217070f838321c13761dbb043d8599c182e0b270b53a022618ba08f50fe687a3413e616d2f784c774cbd7e17bb06a382b1c102e16170b02a9e85b61216e30fe6826cc62d20c5ced84de01475a59b098ace826758611ab098600822843fe18b098b2e827ec2c2e48231a3787fc495ce1ed2e184c30043ba69e094484a9a041142d0090f60b80242dc609b3048b8345c162e1f1704dd876ec2f760a7b0bd387bec3b4e1e070ff885b352de189098ee9857ec3bf609bb0edd8269c122e1fa70b66826cc10ba16e30516678261112165d0638859c41692080705038781c137617bb053d8309c2f4e0c170ed387c5ca77e16cd261382ef42c698a0984448774df0120b4904038781c13760a7b0b3387c5c7e79bc098600822242c46099d7c0482d24100e09bb04bd857ed4d02167104f082a843e42e808fc04c307418e20c5d156983423d0130c070b03876ec10f60ca70f939b493a0130c015f8082783c0130c010444820543ba60cc10f609208c2f760a07058382c5cbd7e0b4904d982175290197f1e3f8b6bc42f7da7f18581ac0438fe39bf10581979bde6e2fef17c7866fc63d1efef105bb6afc62cba0c230ff9bcfc62ffa1e8cd9f8c22242cba1dd362f8824252be20d3d0b1a9e0152de2768f06169aa9cfbf209b3042e87b4c135227d8caf8c597413c65f950b16717c61112a681063882d246d660815040e82174bee2099505d47c7c613061f0f0ee787e7c14fe09ff0526a9bc42b7dfef1c8788ced42cb6095b05ad8222c3d161d8b0b258572c2b1686f0cb78c22241212d8f0d378c7c0d21e251b0c378cd0254e81faf186a6856db75e32739408076bc616069af18fd6ac043d5e31f4d05cb6abc616921ff1063883423e5e3a0111a04b6f83a5e3462d05ff64bc63fcaef310b8482c558fc182f1bd16857fbf9e31f090b24820dc2c6e47f6f678c205414ca16e3101c8225c152e09bb0bdd8269c10ce38d90b66976fbf1e3299d05bb6e3c6418a0c5cec78c27c4418a0c2cf478fd18591e1a8f18fd6a590391e32a9d4068623c6180208890f5d8201cf8f990f1ef709283c6811a0f1840087c2502e20cb1055885ac43d620849062485c3c191e1e010b8082a242b121ff72ade91114109aa811040a8202556e2162579b86adc68d86160d59b862dc618e24588f9b8c7eb43d1db37194d482974c81efd711b9582f7477fe6ee6feb8c574c3ffeccc162b882a8c2bb6088b04cd8316c2e761735377382f4c193a1eace2b8c29743efa177d04ec879d43e5608ab06558335411160a8b0f458596c2e761deb05ed997dc2d4581718f84829742ba6a9916e5887924124a0d25059285e7c18be1e8905c4820cc2c660a9f5408abac5436228850426b29c5efa28a70e538c7eb43cbd8a71852eac1c41116164b0f9582bac2bd61feb046d8576c13b215d97ed885a8c15461f7d065e8796c15160a5b0f6db21c4100217ad049a879d43e82158105ea8248413ea0a30e438cc04c1046c1615ee86c1c63c36089b062d8596c2db6fdb10455832ac2d560a8b0f458762c10b61eeb05ed8586c2d460aa353d8b058571c1a7b18496829743ffe17ad056685fb5476230130fba8208d71c297d10fbe85df42edefe311e6668ec614ba15c3049a8d2b3fb6308150ee99d8d5928209d90aec8f2342ede0bef04cc82064175e16e51ac085eec140e0b17322182c242bf61dfb04dd876ec118e17470fa287a4c13661e717340686c63fca1fff154e87d843e16088b041582bac5049aeb1840a858943f8a0c250f2f82fbc2edebab1154e87d843e16088b25c76eac73e028941379387cac1556088b04c5825aca31a084d0551a0ac5a4220b63498060ac614baccc10fbe87e13b9630a5d0ae9ba8c4134615a305d1878cc12660d5d046e85f4c18661f3f5408a62c5d162d8b184269603331631f612c067a2c6100208157798858943f8a0c2505ff8347c2bde17530f1d82cec1116098b0f8582aadbf01ef31d718960341062160d659887c2c1916168b044582a2c3d1615db0f6d8572c154630250411821e53821cb31cf1887a2c19561e6b05b58306c13b215d90496820043fca0a4d0edfb44c58a621e6f4e088b2e457120a6904a0828c4fa161e791351714c6111208150bfc90bd5d88217bb0503ac90416920d1f6e20a34042bddd1318f57970dccd2e0d2d0af7879d5fc631e710ef182355b1a19e318ae58c095e541ae3185ff85d4c3c760d3b059d8222c3d16098b0f8587b2c12960aab04ec857656862580cf518c29742ba6b5914a1882ccc12ba1f5d1662b48442bb61fdb04458762c3e161ecb05a58aa7413b215d96a188fc9d686330255390750c6109a3f26ca18c7c242ba69dd1067682bb42dda1eed0fe9828cd9062084d1c42720c6102a1fad05bf85c2c2c4a55672a0f8205414ba819106578353410eec161063785fe485ead7d17be8c7c2cae7ab500ebe8f5f852fa30801052e9bc9c2d460aa30f21ae845d9821f2b065585df599821f7d044587a2c799a099b04a5827d42daa1ead1322828c37ba31f43041c970db3ba3a8110fd6bd7435ba391416208737463ec2084d75807d746131aaf517cc89e43d40222a9d7ac8a03446a9af6d11a3d820542c4a77f7217aacb443e9a086f60e887b3531a209350f3a707462bb60bdb37938222c3d1634d30b2d832aca4a6c941040f7db4614bae0810aed82f6c11161e8b06958596c1956c94104ec85765ec22095905ee82cd415aa1e74d968c2054156e0cb77a68b82042bb60bdb37938222c3d1616b70b2d832ac2f4ac941381f7d3463d9a092d049a879d411aa98d1379385adc3ce21de36c68ddf0c2e1198d18400829742d460aa34d60822f42b86088b6908857ac2bb21f4105ea6034614ba15d3041caf904ff4e72372e1b6bd47b6a29b515ba883535cea1b751fa30b09443ec2354cf3a8caa75f6a2354d40c88cbebf6a3) (ReplayFast.packedGroup 6 0xcc198444827c43be20b49050385eeccde1e4198ff287ffc3d8a0ac55bc07e0663fcaafa172e0a538330330a5d5df4825743eba1f03040087f959cd215db0eed82f6c3fb6088b054587a2c3b161f0b0f65834ac3c560cab05a58d024604a4ca10f18a9c84124215d905628256377d39be90abfb67a337d3fef1361bb67a357d30b093380857ec658a338cd9f4c7f9418160a0b044a85a55dac1c3e9ff7882934177dfde98fb0a04037bd31f6112b687fac11161ecb18129c6fb1bd31fff0fbf833fc1a1e2c750537797a63ffe1f7f067fbfbc30bd368652b929c09cdd4dd9e98f66aa7a43e06fcf0d4f4e07a43c4a09f705278567c10be165f052687a7dfde2faf0c0f4fc7c5ac52a8117eb487c0dc5d21fe555748293535d2fae906278233c185e174f0b0587eb4e3bdfae9d808835358f929fc8cd74c29742bba96c8d574c7f9414ba1edd0b87857fd6022160b4f9478ba6102a0a5d0b1298e3dd9d21edd0b879bfbd9cd1ece9840087f9414bacb690b7487ba413d20c4f046785f3c12021f610f9b87d342e9e73df053a824b521d21ec5056282e3d35521f8ec874c7f95590269df217a9d63c3e5608ab0655b4aa411160a8b0f4585c243c36173b0fc582c6c10b60bdb04d8879c4714a0b8f3afa82a8c2d461ea510e772da6100298b106a687d841ac20c6104db821dc166ecdc10ac07f5a63fca0815052e8574d7652e0a90b12968fc1a9a1f035808ab9a4134615a305d1878cc12660d3306478357411ba17d30619825dc125a0a4d643485c243ce215ef0f62a4bc414d61e6b044587a2ddcd31f0b4f186b9a6125af668e734c2975480215d2fb34c7f9414ba15d30526b21a41612170905b8831c42ce21e714478826ec182ece29062e97fc4103a1fcd04099e014e6720b730f4995fe541e20a0b0f0a85a5508d21d8305c185c3c3c3e167704518df342bb6179935ca611a610021f0975d485ac45a4216f738a28211390d309230afd877ec17f617fb0ffdb9aa413761dbb0bdd821ec14f6170704d385a5c3f4e16e70f0b85b359c520c5d2f5fa7924183a4fdd13ec82a0d2be2167144788812bd7531f090ff28574c12460b090b8482dc413620c710b38879c511e209bb05738305d9c520c5d2ff8820743f9a08133c028274ce6720a8305b987a4c167a57f950788282c3c2a0b150b4abbaa56d520b250f4482e24136e176f05f78cc753e028f410fcc85e64ff8a7b84f754c297419de0c1f44a09aecc3e55b6a99c52bb585f7421eb6f354c57ec3ff609bb053d8359c122e1e173b5366aa63ce23b8f0f498d6042e1289090bdd97afba55308890afd877ec17f61ffb04dd876ec2f760a7b04038269c1ace09170b4b82dec3c2e0b490b6693f74a3ea98a90b38a23c56902352372c8662a62cba1dd34af8907d41a7a61bf04d982a4c10ba3794f054c7f955e52170f0aff8582c1606b0114f94c7f94178a8170d794c35343e06b011539482935a5e2c7c963f8a68a34e531fe50f2f8582c178aa0f0dd94c200414ba16e90f7485ddc189e08cf0ae785f3c1a9a1f090444820543e6e092d0526aa0a42e9e16250f8187b643e560cab0b558222c3d161d8b0f6585cec12960bdb0b0d8c094a87e38a5055185a8c471a1e3104988563c3d8616510688827d42ff209490f3a90bd42c521e3505a4ba0259c53159d04cea782512121708eb14c7684125ab228f314c300417f60d09045085fc5a01216c11300668a6181e1dbf0b4f82afc3f6ebaf10bdf6c8a610020815052e8574d605216e90f748313c119e15cf0be7aa0a42e1616250526bfd242e9e9b090f8187b6599921f2b065582dcc11161e8b0b9d82f6c6da5a829861782c0c3f5ae481144c6c0a6102aefc90b1282935269296c963e487c0d60220d4d4fe4f29c52fe1efc9860082224102a1dd37de4bfb258f92170b052683535ca91c7c985bf8c0454fe1fbc98f848574c124a0b250f7b85e7c18bed3c90f2fb29c54fe1d3c98600822243fca08150ee985c2c149a0d4d4d84b51243e06ccc94f24832cc2f7616176724826c418e216710f3882d25a012176f06038581c15421f210f629c1d43b76087b05318329c3e4e16d3047a827cc3d19fec9840a829742ba694c951a48268c17460c8f4b6485c2c149aa6c8cb64c2ffda5e2a7f0d364c7f943ba61f035808bfd25361209776a24b33253c920cb30bddb3924136216710f3882425a01215ef0fe087b14ff8a1f05068aaf0253821ccc9af5f85eec177642576a24b292329930815052e8574c3b060b830b87a4d242e160a4d04df87c0c114615db0fed8222c3b161f0b0f6582d2d0de216777fa4d095c2dc20ce10f5d856ec17761fbb063d826ec3b7617bb043d829ec2bf60c270bd38599c182e1f070f4b8281c162e0ba70fb3834c42e6216cd59f864d262bfe82f153f868d26102acd490b858b804162e17bb05dd9095c149a97f0e6a4c300411121dd30526835352fe2e549cd84b512594920cb34f2485eec2c2ece490638859c41692d00904038301c2c0e0aa10f90826ec3b76087b0b338329c3e4e8088cf24c2224140e1e675c78739261802081504fd82fec3b4e08670b0b834242d9a08a15584a57c5a012391504f287b051611ca498600a2824bd7e0909045085eeda01209fb0ed38219c3d82e009558485b34ed1e5bbf0ac9830b516120c1d19a275126180208890b2e8774c1a92fa8904848228413521ea9680487b05cf125ebf0bdd8219c2c2e48233b4796efc13660d170b8b876ec10f60ca70f93823d5af121ed30f7e857f43d19d7898b2e82ff5e7e1e7898ee9a8624137617a705738305d7312dd8904f1a57c4904616d30b6685eec13e615a70b9382a9c3b7608f50f1382ed43d19dd898b2e8774c12460d3d054182d9c2ece1ed30edd85eec13e61e27065385c9c176a6d24dcc4c597415260c230f6987fcc2bfa1e970acb876ec10f60b270b539b4934313162706938229c134e0d670b4b823d42d9a165d0ee9aafc41a7a0bb504f187a342c5a09f30fd3a12042da5fa89840a859756912a6810afd877ec17f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43f905fcb5d653381e37985d6829b553d1c379c2bc82d4c3c760d3b141e8222c3d1616617734735e614ba16dd0f6e82cfc1606d8610f6682eb42cdaa9e8c2bcc2eb42cdad9e8dcbcc7f942cd217615fcc7a5e6189a15bed4bcc7f94102a1fff4c9c829dc4172084d7978829bdcbd21ebf1969bbee43e2ab679055785fe5b4f217a50f6285bbb6cf3f4611a04a9e642cb6095b044587a2c2c9615cb3cbf769e63fca08150fffa01e43ec2f8190ee282b143d8a0bad0b0f85bbd98f217bb0ed38219c2c2e89394a3c87955db31cc79840a8281c3f8e0b1771ccaf60328f3081505dd87d1c158e1da704338585d12721e5536df8342dc0f21de30f389208d36b20c351c8a781e792b21d935b408ff1300f31fe5040a87ffc2dca0ac50b0f7bee79f720bad57d073ee63fca081558dc82e5410aa16550f2a9b6fc122e0d17058b826ec3b7617bb0bc38291c1776b3b90b34bdd6367731fff76cc8768558c2dc0125bfb0944155e30250f18824c42ca20c115cdc8576c3bb60bdb044582a2c3d160d2b0b2d878ac1956783edcdcc30042d460aa3052187b0c3f721ef90b60ba5636373081540dc85ea43b2a1f95052aa0763037308150fffabe843ec2ac616e0092dfd84a20aaf1812878c4126217f9207f8594410daed990444820543ba61fff0f66824b539b2a73904d98245c1a2e0b170f8b826ec3b7617bb053d8241c168e0bc7052382eec1a8e1e0751ac85bbcde4e667f0b5182a8c3e5608ab065585aac3d86088b054587a2c3b16165b0ef587bac2c3680b904ca8579516e20b48c05cc30043fca08150ae9825543df20aa5065087a542f020af30fc0bb584524265f6d39cc7c24111208150fff82dcc3bcaecd976b08311c148e09bb0edd82d1c178e0c0704a38255546b20aa5063285bbc16926f27333f858a42d460aa31490822ac2d5609495d2c82a2c3b160a113913877ac2c3665f6cc9cc7ffd2c820bad6f1ca0e0312731fe50fff82b143d8a161f0b778778c3ce216d361ac8764da871de39840a85e34c81e4a0f1969ba8e43caa6dbf6b1cc245c162e1f1704dd85eec14f615fb05dd8781c84ae4472f51cc7f943ffe092d68ec821b508720ac50f628587c2dde1de30f38a50e484ae1ebb0fdd826ec10f617a7060b82e9d86b2d4398b66a57c32873165d0b849680d3702e6a8c21cf2764111208150fff9537dd1e2add10557829bc13a2c7d9212b833843d7615bb05dd826ec3b7617bb0afd82f1c3df61f0704c38291c3d2e0a07058bb76042dca15e5557871f6610020c01044490bd4c71ed9810f9885a442f021fc10ac085b543cea17354eec82d245ba61ef10bdd82c24162e9498ceecc7ffc100e0a0704dd85eec2bf628410b848587c3ce216ef3793a25042d461e4369087676614ba15d30bcdaac043f35c9d9840a87ffc100ae8f1055774766102a1fff069f85e35cbd29758c0ecc7ffc109a20b946f4abb659ba216fed76cc774c3ffee39904038301c140e1e0704dd876ec2f760a7b0bc38291c3d2e17670f8babe843ec2ac6125bf82abc81fe1e310498859441822ff590bd6bb36413669cd98f0ebb3c3d9b30801052e82dcc2c46ed610f7c8266487ea09d90f95822ac195616ab044582a2c3d161d8b0b2d85b6c3bd60bdb0b0db2d64104616a332fb85df41a823cccffacc59743ba6f2595bacb6e6413660d3d0661ba003eeb3176179cc6dd662d26e758ebacc7e35682197598fb4829dbceb30b9d4dcc69d66171abd98e3acc332c7bd60acafdacc21343f1a47b7056b66d661802b6816c6085e0396b30a5d0f2e88ab3e6b32c3d1be19a77ba6b3fcf104268e613c6b31d97580868d663bc68ac0e1acc274cf00aa558feacc5cec3e7608bb044582a2c3d161f2b05958256c2bb209d91646b916412b1a5598b2e8248c1a7a271305416e5663fca0bf97f789423bd2b30ca10bc06a5662c1ee158e4acc205410e21fa573146c566197e084d6cf4645665e72fde8f0acc7c243ffe08ed0aeb82f5c121e0acf046f82b7c3f7e0c7f0f3f825fc1312bc591e426596610021581064882484186186598b0c82864b279ba598ff287cac1956088b0f45833ac3dd622a2f92cc201c140e1e0704dd85eec14f60c170bb387c5cdd4dbc598ff2820542f6a945904748353410ee0bf90426b51661adad9e8ca2cf61647109e4598400829742e4208590f3a87af417b9d8598ff282fe4109a16690bb0821b43fca1dc50f81a53048b4eda617240835d5ef32e660dfccc7f943b8a1f030436a530546820d757bccc222c720a1f0b493065e661002eb990f8469e674a82f0017000878c4f9fe0930edccfae042cb99b998b1187fcbd7330949064882ca43c82e810f9ccc21b4a206e5c146e0ba303c7330889040a825a416d20b48fecccfab43fc9bd99edf0a804478399d99862687afbdb331fff0bdaa37a5fde208790f5f87c0de5e2c59921399b6fb8b331fe5040a87ffc3ec2b3e97c0caa264d0ca85e950cc82b142c3e17f10ec985b9557d1a199860087c2411121fe5040a87ffdb802c251747892dfc604a0aaf0498878c42ff21651217aa5264161215f105f885fc41692161f06038281cbfea1dbb0bdd87cac19560987052382eec11161e8b192985e043dd60bdb0fc082a8c53da1ec30b6488e8c3df194998444820542bf60bfb04dd85eec100e17070f438311db631a8998444820543ffe17ad720cb700584a2e8f125bf8c094155e40ff0498878c42ff20c110b2890bd596320b090afd82fec137617bb040385c1c3d0e0c47048bb6c662d2e1fc705a485795bb01cb19840082224102a0a5d0fffb30642c3e5ff5391387cac11560cab0b558222c15161e8b0ec585b6c3bd60cdb0f7582f6c2c360aa30b5187b0c1486a1190bdd8281c169216290af2b578472c60a0105b9997dc3cba0822d08cc30043e1208890ff28205414ba1fff04fd82fec2d0e2dd30ff8935c42e120b490fe08760413621e7104038301c2c0ed5e10b77826ec3b76087b05b2832a42f0e0a470ae382e1c3d2a23815ee887be4154a0b3d0f9e87794e571) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9f04ef821fc14eebb450ff287ffd440a0d3f5cc2821343c2a0b15044a85a54714afd990b9d822ec11161e8b0f9585a2d98898925db128775c3c1e16df0ebf831dd7c4a0bad6a6285ed57989be25840aa8815068a17b50426882e5518a08e94c0c6d89610021f097e12832c415621f8905fb82a3c2e021589059ba28943d1ebb455902628963ca6ec816ba287f942f6a084d45828205411d2d584fe12c2055440ab0254412a0d142f6ad8056ea285c2dc84a0d770426b0fa3c84b08154c128327c2b6e084d5462823a5a8b19825840a85894102a08e9694262097f9e2fb590ecb6c096175a176d6a626409614ae88c4f012c7f95440a89c504058582c112a16951c5285cec1176088b0f4587cac3fd6179b0b458256db78a08b10bcb823dd2b8ae744ede2c2055440ad9c50bdaa20152c820bad72e2833a5078a1e8f069b85dfdba8983c5e3628774d9b8ab5c5055985acc151ea544e6e2c2fdc193e16df4b226d7172b8a1e0f430265716131abd84f2e2c7ffc2fae0d0f0fffaf6142f1a8380ece2c7ffdf68a69df1642aa505068989c5c8e2822c43c1e1f0f5d62647163ffec1c506a682c3b838b1fff5f628353411fdbec58fffbbb141a9a087ef762e5b141a9a8ec4e762c5ed506898ec58fff82bfc2fae0b9f7e6265b17598abb4506a769b162c4ad284e362e881415ae1f4d49406eb163ffe098d7e78b2b141a9a0d0ee562fcb1415d2ecc4f962c7ffd258a0d4d05cf64b161a9a1fff057f87b3c3dbefcc584efa9d13798b1dd70f078267de989ecc584a7a8e13598ba2050bdabe013198bbb45056b7d3163ffe8345043f75317c98a0ad75808793161a9ae3590ff282fe4109afcf1510287d8549c2f818d462c7f942cd2ad84c462c7ffc2bc21f970bab87f5c146e09370ff2877e53e8ae7790f2685b5b3e8b8f4504eba5d151b0aeaf0c7a2e8815068aa80553bc75d17768a1ff6cba2eed142dade745dda28203b4e8bdb455cc271d17768a08bec3a2c7ffdf68b0d3f5da2c7935b68b1fe50fff87dfc19fe17d7068787b3c3b3e1edf04a6829dc17f21fff7cc260d173382e2050f2690fe3ba8b17ff051f954f43c9aa205065f8c2e41a9a0b770426ae5e562b1a5458ff2a881410161e15058a822542d2a38a57ecc85cec1176088b0f4587cac3fd6179b0b458256d2c8a8e4557228fc34119abd85065f6b91616ee67bf6622639161a9a0b772bfa8213443dd96458b2e8774d188a17830fc18310c7e1aea45154eab113d48b08151e46b2505282215d904ec859bc123e09ef040c82665b70a16e50b5785fe42f4a37590edc6b1163c9a173ee622cf07510218c458b2e8774dc08a1fa3063183534102a0d770b12a6a04182e09bb04638fc34783a9b0113cfb250412de0999524082c7bc08b3f0d75c2bee14e27ab64127e3a5044a82ec78573c285edc176e1eb70b5ba961442065bfef3c2e88158b0ab3e8e3c2c205419d2b184fdc2e881410dad880edc2c20050cb20a5cf5c2f4e14aa7a2a9d3b1ab2504a82eb184e9c2c7ffd60221ecd0f3668e163ffe09cf5102826352909bd85d1028aa7413b2c9417d026b616109a176178c263617440a9584fac2e8814111eb958eac2c7e5db3d19585851baa014a6ada5859af0ac6138b0be20553acb1213f30be2054ecc6e6163ffea205069faa5e43ffe0d3f6c0285bfbe30ba2055fcc6c61610020a5d6542aca141aaa0b550baa87d5c3bee1f1f0aef834043e020b5d066e87f943bf278453909a88143f1a7ebf181287b2c11161feb0f268357c3ec2256ce542e8814189e1e4d72026ca166172d285ed02b721411ae0bf705ef82634726aa2054dbc77217c90a0c570fbb82f3c131a0d4d045bafb05440a8204ca42fede57d81e485e302826355609c485840087c243fca0a5d510287854162a0b231c52bf6642e761f3b045d8222c15161e8b0bc58332c3e560c4b0b458256c13b215d95d82bad05d0220b410ac08248410b20c3105ee833242c329658dd82c20043e120cb10558ba043560bf9050f26ad413160b16690ff2a88143b8a0b6125bfba0443c620ccb05658222c3d16084b0b2d85cec17b63f0d4c02b20436a0b0ad70ffb82cfc2f6ea2050526af0142c7df905846682b5c167e08096b1c87ffd440a1ecd7f028280d60221f4d0f36858fc2f366cf76cec7f817cd52092d0fa6bfd24b47e0b090b84b10142ce288f104dd8305c13a653bf3b3e718162f6a860584c6bc813f40b15d97b08bf563b40b164f044f87934153e28850426bc8161012d458d902c20043d02d8050ffb78817f80aa2058b078233dc2b18205d4028fd93f80b1f8d5e02f5d647e1a165b04ad82d6c11161e8b0ec58592c2b96158b5208790161002098142027101618e2b804c202e20141a9df805ec02a2013700be6a90b84760162f6ab9f8cc02c332cd9eec758d402c7f9417f2fef0c402c200414ba1fff057485ba43dd20857052b85ddc11ee1e4f066787b3c2b9e17cf0fe7830bc3e061fe5185caefe4112a38a50b9d8222c3e5669deddfcd54f46f7a084d0fb087b643e5608ab065582aac11160a8b0f458262c3d961f8b04a587bac17b616cb1812824c43c62b5f90fb6b67a36bf31f090ff287714c9fe086d72408e11419929798dcfcc7f94102a1fff0f298582c1606e6f905748215c14ae08f706278793c119e0ccf0f678573c2f9e1fcf047487f9410120d4d0f9b82fe4109ae37979ac79be6102a0a5d0ae987ffd52b2d4f90f518268c2b461e330699858dc126e0c8f0b47820bc107e157f06ae823742fa60c33067f823a519f209776978a590319f31fe505fc8213586f1d4f98ae987ffd81f21733041b828dc111e0bcf05ef859fc3dfe1f7f040a823a5a1f282f14b20743e63fca167705fc821359af1c0f9fbbcb3de43ffed7790bebabde551e20a76d7bce5de43fc9cf798fffb5de43b3df7798fff8343daef3c77955bc65de617f28778f3bcc21354ef30d4d05cb71de7a6b29af0c3bcc213522b1fb79edbc83534116ddb79ff788fd9336f328e77f788bcd356f31fe50ffb82b5c153e) (ReplayFast.packedGroup 4 0x7f943ffee46505748295c11ee0c4f0f678773c3f9ef1a4f232c7c243fca1fff4432822c410921f970fbb8343c3e1e0a8f78d2621963fca1fff4fd285d5c2bee1f1f04cf8767c14be1df9040a823a5b4099fa58ff2859743ffef9a575d2878f413061ddf04ff823fdb74a0bf958d2b8815d2f2173eedd2ec694c07e173ef5d2c7f95e74a094f0417a4693e74ba3a50bfb8223c2d1eb1a573a268e963ffe9da50fbf833fc3dbeb1a543a2676975b4a0cd744626b6963fcaf5a50fefbc693eb4b1fe542d287a8c3dfe1df9485287c0d8e8985a5985ca8693f34b1fe50fff857842f2e0c570beb830dc3c6ef1a58efca8693634b1fe50efca6293234b1df905e7a8e13434bcea50eeb8783c199e0cdf0b3f855fd214a1f0341a273a961002b6a504c0a5b136d4b0815052eb6a9413ba083f5da287cfc11d2d8b1790276a961002f2a50540820dd214a1f0346627ca96102a0a5d765285b7410be08e94e52b60142bfe170b0fb6a9b13394bbb45059f7b297d14a17b55c52a629410020a5d06aa82d542eaa0d010f8082d7419ba88a4dc52c20043d0298a58f81a4293d14bd7455da28357d068988a586af9e115440a084d5ef4642963ffe90257012a3c9411621797047b82c3c2e6ebb45040782135eb098f25cb62820542cba1dd30fffa4c94147a163d0f59830dc3e1e08ff0f3bb3b15a98a173f05d682135518a08e96cf464c963ffe8925057f85f5c1a1e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106)) (b20 : f 20 = true) (b43 : f 43 = true) (b56 : f 56 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b103 : f 103 = true) (b104 : f 104 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 87, 113, 153, 168, 207, 209, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 87 ||| 2 ^ 113 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 209 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h209 : (2 ^ 209 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h87, h113, h153, h168, h207, h209, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b43 b56 b76 b84 b103 b104 b106
