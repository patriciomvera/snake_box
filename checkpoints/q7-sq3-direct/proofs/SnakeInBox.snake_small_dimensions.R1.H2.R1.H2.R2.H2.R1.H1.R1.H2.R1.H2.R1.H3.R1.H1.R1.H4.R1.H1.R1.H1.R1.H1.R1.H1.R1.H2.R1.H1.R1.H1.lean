import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 2348867587)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 92919001325701) (.fork (leaf 118482109704489460334379140) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))) (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))))) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 18143082815497) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))))) (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528357404677)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1384489) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 92919941079177) (leaf 128104984289445)) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130304812884139)))) (.fork (.fork (leaf 130303739125901) (leaf 130304812884133)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783085)) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642742935)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (leaf 192))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 124807926014083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630151012359) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 48933166964805) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135754527527676485877768)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 1695823) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131406606491851) (.fork (leaf 122609439662223) (leaf 131405532684431))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 121510330785941)))) (.fork (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 135804116164807) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136904298930391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930329)))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699514015)))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025179297) (.fork (leaf 123710025113761) (leaf 123709622460577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174052606756505026764) (leaf 148707174039094307952623788)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607277))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 70927023824991)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 116061638510497148659695712) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4325697)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4260199)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4309353)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4227457)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4473319))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4440565) (leaf 4473333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 14227767307) (leaf 14228217940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 116558433779736)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 14227824724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2597815090a8687fe07ff03ffd96aa4b6103fd03fd80e900749076703b3c0f240f2603e601f681f6c0fd607eb81fd40fec07f243bd32d390a320a9702a412da996d68aae055b088bd19ee38fd451b814780e4c872843daa36780da42d73437701c640dda0be7258201e85161c36ed042f8858119fc8680434121a1119fe0681034181a140d140d46036301a241a3c0d6f035081b280d6c38b320313585a5b0cb6682a1b2d8496ca8ab621dc399d87ffb2d54898cb9ac445f054243ff12d548f1884fe054b92a5c0e900ece03c901f681fad2bfe0ffc0ffe07c7a3e5d952ecb36427f478c82a1a1ff81ffc4b2f03fd03b3c1e4c0fb603fa81fc90ef4cb410523b9e782a132ce89664854e022801148114c863a1ffe86761117a2c3a407c150d952e867e027f479983ff12cbc0feb2cb60a868506952f054343ff01fe81fec07cc07eb81fd80ef484b202a12150d0ffc0fff45870858119fc8686467f834380d1406be258701e850a0844c644ff02a780f58cac325702585a55a415090a8687fe04ff8e3658ac6850203d6222588770dc1e5ae684c405f38e6ac9566a0fe0a84854343ff03ff8095c478c427f027f813fe0a9e02a312a5c0f5887a143fd03fd80e920ecf079301f301f6c0fd703fa81fd80fe4cac3257032b740f6a85220433b9e783ff088bc959c3fde10ce054343ff0e79d0a400f7e459b8876879348d1f4693233fc1a1c06a90364492d82a1a149074b2842d13bda1b441b8c17dd03ff0219c7fe01dea0a84854343ff02f9c956646e5454f02a5c95680ff75d2ca219c0ef484b205a3b94ba4550fff82a12150d0ffc0fff433b01564445eb8fd43932393d1b3c06d1037401b40161c4aa042168884871fce79e0a8487fe1c94228dc0a3c0f7e43daa1348098826fa0a848ffe07ffb244c925284ae23c6227f813fe0500054f01518152e4a6f03f801fc41fcc0fe703a181d880f1a078e07c781f581f5c0fce03d523cf994eea22f45870219df1543ff894a607f4653922f9e4df4150d4fce8520502904004241a150d0cfc4a5242030203808700439048b812300e64073c03a281d180e940e96039a21cd994a6074d47ffa2c3810ce059e2297a17d017dc87027646150e0a8685c54328b290d188c0625031301da40f2807ce07db81fb41fdc07ae64e024208200a3ffd94668412022c01d480eb20eb703b001d940ecc076a251a926fc3b64150d17ff0412944c040142a1a1715944e896f025c03cbd1dfe8bff02920969089251f9235e410050908854365092104008220877021e039781ccc073a039e81d081d1c0e8f074b81cd51cdcc9be45f3bc6482002150d0b88c9c744b3012d0096a096e03a801e0c0f080f0e03c503c581e3c0f1f079383bf90efac93224f78983d0a44052003c021e0593b4048344338167848d6048e4236811f12a64144a2abc871247132389d0e28886702cf036781b3e06d1036901be40db806f106f70393c0de818d303c432745167c846e1a4e86944697233fc0d020d0e06a781aa81b2c956e0802848442a1b17480f0285201220a7f39094c042811df49bd43a881e141e1e0f1703c801e541ffe8b0e935149b71fff49b103d401e900eaa0f5603d349b585870219de42c2cdc1ffe8b0e0433be3b8f1b11f90934e855d075b01f080fa807d803ee0219dcca4120d0a868650443381678928221c5249c326190b4c0b4f02d403e381f4c07e803f6024380910079d5224926281eec852012c222f9c6b2ea211456b0237d236c11c00c78047c49ff0b26a4c123e181f2c0f9e7327040042e2215787824497843f501fb8790a8be70587c4a28200210050908854347ffa2b9c48923e3b479fb252117ce280f42a9015500a44052007b3a1ef579348d1f467f833f83d920408441f082290c340b0f0cba115e41c6e871e4dc6010511b3c06d2038081c4015cc1b3b0497a11085032a09f457f0634c0b8485b00fc5040047ffa2b184392330402042e639373c10010906880f022c8116809140916076381da227748714925c85a607c701e754354854342ac09e3971aa5f767806f24e166e44bc431e011c1f17415090a868ffe03bc01dd80eda0772074f0397c1dec0eef4773819f8891689fe04ff814000a9c0a9e02a302a5c90b9228608f209ae02a12150d1ffc4901247ca1cb81d8c867e23cca27f813fe054e054f01518152e485c9117054242a1a3ff81d2c0fe7433f11e6513fd229e0a8485434328a3ff81ffec8cd433b01564445e867e033c833d80fe007f107f301d0c0e88076203c681e381f1e07c803eb03eb81f9c0fcf032f2393d0da206d007138888c4424155e03d52a1e85ae609fe079f23d990882051e0587085a5c9441509918a89fe04ff9231d90db22a61ffc0743918947998613054242a1a3ff81ffec8a903f801fc41fcc076203c681e381f1e07d607d703f38861287aa4523827fc153c0a97079f2ed6517ce0bff03fa22c39c94415098f3289ff02a702a780a8c0a97242e489482a1a3a7c1dee077903b701dd00e60077c476f23b7d0a480bff13c725cd82a1a12c891164882474781d300e6a8e6e596ec7f08200a1048104c0766076b01db10ea8875645ffc21382a1a17150ca2c87842ea817580c4a062603feb104e21c521d51e5e8b478285386845a383d791e8e87f903e803f7c1f7cedca0a86886f039701cc80e72073c03a081d181d2c0e5f439a21cd9148e2223436881c1865caf9b60a86c84e44b3039980ea40784078703c581e3e079403b6a3bf90efa8a478dd33c0302a1b1ea890724836429301ce80eb2078503e101f180f9407ce03b921e910f328a471111a1b440e0c32b17cdb0fff474701d96376c3ffd9050075503d681d581cdc0edf6054a1660161c47e750b021a193ccb12b20a869e36240b211601cbc075103ac03ad81d7e076403b483a791d4e8a471111a1b44655a07067cdb480d03d101d500e6a0ede6054b1f9d42c09e667251048442a1b1ff10ab004b204af812c41d3e0ef703bc81db80ee80eee077301cc0125eb8d576b347d223f39112886d447f4074f81db80e61113a0a868a4723f80fcf63f6c1005090884108f714142024222c3c815284951c73c41e82cc11f8c8fc48b0f5b9343661def040142a1b1f59148e05a223ec2104008220e971c63bbba9c0d0ffcdf6c43a7c0edc077403983eb790b0233f90d048686467f81a0c1a1c06c6036501af8161e2dc923d8810050908c448222511ee508220877021e010f4092c092e196ec7b29f9ebdfe8208821dc0878043d024b024b87bcaeeea0b88865042cc11ead188e06240c93161666c5054342d301d080ec00f1707c701f500fd207ed03bb21ea10f3a8a471111a1b440e0c32af7cdb11e623c921d000e84076003bb2ca12054d1c3d0e70073a03ac81dc9651b02a60a84847902570219c0a84854343ff03ff88ee20748076701e481f2e07da07eb01fc98ef085591117a28fdcf3c15090a86c70f45578e79d147e39cf74fd04004241a150d1ffc476444070245c0918074343a281d280cfc05068d770543432823ff88eb88ca7032a01fc10cfd1d3a1ffc475507f301d880f1a0f8f03eb325f82a1a19f88e96048342a1b1d35091405068e1f21c508f3470f8241a150d0ca085a605a7816a00e840ebe03b001e281e2e0f8e07d301f500fd207ec03f682438091005061e8d91ca90b300fff458711cbc1fbc85a16505472d238f88ae994087d6c3e9ee6a28e260fff45870cabc289c1441239003f79712eb1738af5471843452345d19fe0683067f035d82c2c87221ffe88af422081e752abd15ea0b3c059d07ef2efe87dfc15090b8887fe2372a17240b94060103a283a381d8e076503c803e580fb007ea03faa3fb88ddc8479025711bd50b30059e02ce81fe177f41f8a8d9607f8443387788161e1b6b1dfd3e9787ffa1de1815285a202b087e29111a1b440e0c0b0f7cdb05c443ff11af5172c0b97062301d281d2e076803b501e541fde07fa636a21660898040a91ded46d1077b2fd56054c150908f204ae226031b2c89661ff20a848a3f043383ffd731429340587022bd115ca89009a98110034441e5434a33c038d77086777e9040042e221ff88ac68966025a012d4096c096e0398839980ea0075203c203c381e2c0f1f03c921e500808040505c701720161e469f234d31a6510cef4860b30469b605882cdc797502a43b6d1a5c0edac0597d71054247ffa12b8161c086722b8115a87738c639045721a291a2c8d17467f81a040d060d2703520359c1b0c06c906a381a440d5c0d8e0aa9811f508f8c63a23238120d0908c66e22b483bf93718046e0247318e10930044d125f054242a1b19581dfc84f544f3b08440c200a6e1c77a29bc0efa8621523581e051c6e871e43c0214801b3c06d2029901b841beef3460906854347ffa13c8159e45d202370f0050f02848e42ba01480093204ea1dac877d8241a150d1ffe84400220812390efa84a202368279c0f028efe429027e785f39f138223461a8241a150d371817dd2310822bd0d148d16468ba33fc0d02068306938351c0d22048e423ea126448d609cf03c021df50a44983e0a868fff443f011040efaa60f5dfe282682bc065d031a6054347ffa2b9c8bac8be70aaf217f80e248e264713a36781b3e06d1037701be40de20dc6037601c081c9e17dd0573117480f02852022f4a33fc1a4e06c90aa9917c4115e8d17434181a440d5c0d8e0f89847c8241a3ffd08800441024721df508921fce1dfd054347ffa1a281a3e06ac0457a11f10ae2887e02200110434448ace03bea13c80b0484e4030e84dd8a1c4150d8b9e852003c0a11c08946953208f9048342a1a1ff81ffec5a50457a1a291a2c8d174346233fc0d020683034281a201a4e0d5f03648351c1acc06c203488355c0ae41553023ea11f108dc08974247213c80932156e12358273c15de878043bea305d0a640cbe147f290f8241a17151ffe8ae7043f011000882077d5dac83bf90892048e4693a1a5119fe068103468347c0d54047d423e3128c08c888d703c0a14248af48e3746cf0375c1bcc06f6038081c4809c80508057309800175ea857026a816090be014627e72188a0d9c86d046d3236780da20da7071b8393c0e2a558a09068d3f498d25f350d0a04a1282d086627a9054243ff01a901b0c09e75f3f04f582002120d0ffc45034437810e008720876039701cc80e72073c03a081d180e908e9602018cb941ffe8b0e22a001d358a90859805a39145d10ce397e8a6c219d468b21a041acc144e0a208c5ccb65416688a4e453610cea34590d020d660a27051042abc5b2a0a86842d04338397d096432c64523b8b290cea1a291a2e8cff0341835d80d920d8e7e71451b10ceafb610d148d175e90833fc0d060d760364836382c2cfce21ffe8867072fa16898c5c15091ffea19d5c780ef290d148d16468ba33fc0d02068306bb034dc1a7c06ae0bc1015c589e48562028e17d882002120d0ffc44c6422c0116408b40e5e03a881d601d6c0ebf03b203b390ed244d20587c4ec82e2215c5524023e50b9b086702cf3f3182a13134d08f204ae04338f48411ec8d1f4349233fc0d0a0d76069f913501daebbca4ef105e08718685434290829181d5eb3551d5d059e7e6f40a91d3d059802a123ffd161c44c7423c812b810ce3f37076ba77898c3cfc9d93e5122d897ec4c047ffa2c3882589066897a3ffe1ffec4bb0587413a859bc4af87ffa1660896ec4b173d5448f61b5112c010cef48a10ce1de23c730b0e82591e36825944ac208f8876a24ec33f90d048686467f81a0c1a1c06c6036501af9f9c418f10144150d73e0879e42ac0f05d054d125519fe0d270364887452aa60d265e3c3362868f81b1843a28d2e468703659f9c41ff81ffe8b0e1ffd39ce83ff03ffd8786448303a483b3c0ef4b9bc733b44182223b11201ffec44a0587010050908c36a222da207c0822043c021f01258125c0e6e42bc017111ffe8b0f030d065d04010be1a42c1a2b3842c08b661b7681a010d0886810342816681ade06b602b0815880b104b4e0802848442a1a15e0889c8826045b022dc09280495074facb9c0965036e81520774077703b991f6c1d301dad050e1ccf0f0a0a8685c54328a3ffd161c443742ea817580c4a062603a603b581dee87fd42590291dc5cd0da80af0040142422150d8206442342590291c161e44251c3421044092c092e073721d39400881f209088495883d0e9f03ba03bb81dcc073086330401424222098116c08b7024a40db82cc02c3c7ee62dc92208bf3e877ba2d1c3fec3ffd161c36ed0b0b0e38988128ef742d137a682a1a3ffd87c484b202d1044b80a84a160442f833f90d0086824342233fc0d0206830342835180d8c0689068f035bc0d4206ca035b027182aa63928428c828dc0a3c18d31f1ea1f480f6287ba5c59879bc68c01e720a848fff474f81db80ee80eee077301cc01dbec30a52248858108640cfe4341233fc0d060d3606a301a840d9409c60aa98e4a10a3205481255814781dbc84410cad9fab827943c18753413f82a1a1ff8135c43b603a483b3c0ef484b21ca5a1ff80b448a2a0802848461b9a104008220877021e81258125c0e8f03a6012400e60b2dd21d321688df750e6477e8874e421682ffc0b8a8b0f0cba069c4606884e04617017c8e67c3ffd161c36ed0b0b10358161e1a711f0d210b442c0885f067f21a010d048684467f81a040d0606850345035181a3c0d6f036501ad82aa605425c9421520146e051e2031039bd0e6a84c41c752404971b41bba0a86c36c475301db90964386842d13ff3a1b490d95161efb861dac0ef760a1a168920bd0d841ffe8b0e1b76c35282a1a1d681f0e0ee64523812c820ee86f946fb236780da207120aaf0419d0b4470d20802848442a1b0cd1104c08b6045b812541d3e8a47025910ced86888598819d2de6436ea36f91b3c06d1038901c980e3a32e72ac53bf443b6210b417fe0b4702402cb9d6efd0cbc865687746054a1689c0d43bb9815285a20c6987e0a185210b442c08432067f21a0919fe0683034501a341a5e0695036506598862e431942cc02c3e065502a462ea1df20a86c30f6054a291c096405a202d002c3dfe142c3c8194859802ce101803bace389def41ff81ffc0fff43f801fc40fe48fe607f381d0c0e880762076301e340f1c0f8f03e401f581f5c0fce07e790a0509e442f0213d8e6b1def43ff8085a278142a12150d0ca28ffe07ffa11e4135c0a4702bc02c386dda043210b02217c841c8cfe434021a090d088598067f81a040d060685034501a341a5e0d4606ab01ac80d8c0d1e034e81a941ade0695035081ac00d9406b60cb3015c86380961620de8554c851242ad479f255790e248e2746cf01b440ddc06f903760393c09c83362451b814780f78bedd1ecd054242e223ff82c2c1553214483cf909c4429c444f86a010a743307427b217a409a28a3766af054242a1a19411ffc21974c698acfd838c8498028f03d99118e04c402990a47409c286554375219a5c69c15091ffe84411c6caacfd838c8a5f051bc06287ff01ea90af0061a210a90998777c15090b888fff56de215280a981966609f2349d0d2a84411c78233fc0d06069e06a301af02a3eadc30a5284cb42e6c15090a8689ae05238888d0da20dc6038e8a20884902dbc5def215280a981966609f2349d0d2c8cff0342835180d4409c60fd5a18200c408c3f42c282f9c0b34d6261ffc0fff6115a2f9c17fe07f445870dbb410be2160467f21a010d048684467f81a040d06068506a301a241ade06a1036501ad8138c15531a3003cf958d0e4a20a848ffe07ffa9748187e8f3e4304010c842c08441067f21a0919fe0683069b035180d4209c60fd5a13a164bc052e130d05424257410882a1a26b9f4b415090ca0a127522505425b76906312c2c41bd210322a7c0a98e4a20802854247ff0ea1d085a085f10b0233f90d0086824342233fc0d020683034281a281a8c06c6068f01a680d4a0d6f06c381a540d4206ca035b0554c83b4859a0aaf2e35166c48712438aa28dc0a3c0d9e06d381ef11ecc86dd06d3011d9ad7412110a848ffe10a6107241e7c84e2126601ea97250b4fa051b814786d58b50303de2b25c7b343ffd088241c5725116d7567f054247ff01520146e051e03de23d9980c4b6160a84854342e2a3ff81ffe8957055381558511c28825d43aa8440dc28dc64219085810f548d9e0368833f90d0486e80713833fc0d06155e0345035181aac06b2036301ac00d9404e14270215c8831a0f3e42208e365567e96d7452f814785b988f6642f28263c5d7ca121f6f417151ffc3bf4500201fd1085a085f10b0233f90d0086824342233fc0d0206830342835180d12069a0352835bc1b0e0695035081b280d6c196620b12a2090dc28dc646cf01b440dd0072207138138509c08c9f464f22f1c0be22ebe1ffc106750a60e3240da20c9f471b01c741c9e4154427909290138c34601e7d0ffe03d5305241ffc0fff45738634c0fc286320318050e1c6443ff809ca04e21a7d0d31431a61f8681523bde1ffc0ea603c7302a43b743ff853e48f3e45f3a9a382a1212b882388a3f07ff104cc1fcd04b20a8687fe2097a19fa096c1ff8825607fa02cf3ffa88f31049109e4086710b20d84c7904f2ea6dda086702cf102f175b21eb6080084300217040882a1a1ff81ffc222f2086a31181d2e079507f781fe91fcc87fc4283026b810ceed460ffc0ffe2084902f43f95041c10ceea1e0a86c10142833ff6829239ee8200af2802e2cdbb410ce36131c78103cc260a057805878fb847bfa878603e82ed057a42cc0a5120c0f04747c0eea070a399c161e05436074afb850a0a1e820a8485436070a3a980efc8505205d228f9759415096dda086709da8efd1147ccbfa7c34842d047f21b7534de36fa1ffe88961c712863942c084410340302b8341503307ff43a7e0b4418d30ebd07fe205401fe80fb440c15ce7affe80ef4c059451505425ccea12b87ff4086774fd05424433c00582a1af3407dc23b9c43c301e301e5e852405ffadd182a1a149017feea2e0d020683035281a8409c4e3e672f8150e0a848578201422c5880b011e6202c83b9c1dee077903b701dd01ddc0ee6076fa3bd880c0bed842d0810b40ef8b6ed10b02585810be0432067f21a010d0486844d38833fc0d020683034281a280d1a0d2f06a301b181a3c06a506b781a540d4206ca035b065982aa63362428c815140a900a37028f065900ee288c703b825f7480c40ede4262026f909c284ca026a817f8660e10877f450fff4220b7db8a20851387b360621430c030b8298c54b67e4a150e0800854242e2211e4095c055e0433885906c26403608f3100e87dc2403b2022af4850f0c0f2f42d0bdfda020216840fa00fdf0797bb809f0d21e180f4abb9c49daba00a01b854282a12f34173d28a3f79750c4603ca83fbc0f5aa89043452345d19fe0683067f0349c0d2211e61e90a1d188f307968804898d30fc9048442a1b002512ae04b204af812c4802a0ef703bc81db80ee80eee077306df0497d003110ce24171f708ffe81ffe85611cf5077883f34ffd87dc240080a850b1f7fe936ed04339000d6c260a3f720b36ed04338f8696c2638f003c301e950f8abe957b770542451f8dbb410cee7426dda08677fe33ff24c698789920bbfef9b09bcd085a3b8689f708ffa031a607c51f0d2219c70d01dd66dda3fd70d0f232380b4a8e16470ba36780da2071203930387c0e3a20a90c6981f480f8a558a08f20b471c0d0150d7db0842d02190858119fc8682467f81a0c0d14068d069781a540d9419661fe1a291dfe14634c3f3458582aa605425c94215200a3c18d307ffaf8f50f8a07e003d8a231c34e219741fcd255790bfc0bf703892389d210e0d9e036881bb81b8c06ec02720fe8910fc04411c75079c8241a12112d86048e424c024d9125e85ac30f5040142a1a17150ca28fff45738404909c0bf2445e301320131e0bc70311238dd0e38871d46cf0367c0da206ce038081c981b6c072a06df0105115cc042c0214821580b048581423f218600b7808d6432f214d833443ffd7ed63f6342ae81cf41e1e0faf07dbbf6587ffa21bc0e64073c03a303a58161c04347db10fff5faca18041d1c076503c801f601fdc0b0e021a3eb79f9f2fd090b443f544c69beae9fa8239780e7407427e77328402002120d7e868458022c8116809140751075b01d900ed204347e6f328c7e770ef603bb01dc81d3cfcee638065b20ed438681ded0fff458738c58a2406218aa9b36282a1a3ffd161c3f311f5d8e5f074f415090b888fff4257028fc11ee8d1f4349234990ac487ea0a868e9e42d1397c8200a150d0b8a86515f7b818890c428bdf030c050e1175e90870667019980e248e264713a1c550b848d9e06cf81b441b4e057e02dc81b740df206f806ff837181b4c055c42a0a13500828848442a1a24bd7df084650a1c211f90a6c05150ab9056e274b04014242217151ffe8ae7071ba1c751b3c06d1038081c4850c48dbe057302ebd0812041c0617017c808fc93a244a7858082a1a1ff87db21fda098aa1fa0a6404c41e3ca4369432c19f8ca54fb551dce85a23cb5054242a1afafd08b0072e03a901d640ec0076503b503a7d168e076c5c71227f813fe0500054f02a5c66e28a4705f3b9ee9f5da397d0b4418d31cfd3eb743b6a168831a61e2264fc3e990c698fa707d5c3eac0ca8288640b421df21dec85a20fc905425f5321688438a0eee07733ea282a121f100f8a07e01c71227f813fe0500054f02a5df4d41dd90b443efe161ef9f60ef085a20c6987e28523bb5982e223ffd5120868a467f833f80d4006a406c3013887d0c888f1f42217a0158e173608009a811fff054242e221ff809ea89e742f3029d830a4f7f91aec8cff035608835107c3e685f3883b7d0c3424490cba3e6582a1a12c80a868a477cd9061a7c4b35974c6982f9c4bb6f8f61dbc85a20c69879c8200a12110a8685c54328a3ffd15ce392845f386e304114a5db5052a38dd0e38855202aa01b441b3c0d9f03680389c0e020726072b8377808288ae6026286cec125ea81942210a4b8413e84f145d7a2bf80c1c05f02a630edf42d10f4f82e22194173268c470312019250d8c86c8467f8343819fc0d270693391882e2219250a28862c5ba505435e42aa05117ce052076b3054347ffa2b9c148e22234368837180e04071d07278a209db2415091ffc3dfd44ab812b0095c0a9f02a60153826f021641f0503f980f1c3a001eff3bde9d1faf81d742c1dba7bfe3e0443ae3dbd9f0121da9eff4e1a01dec0eee65a10e970b0b39288200a12117b228be71ecd2f75d08200411043b810f0087a092e074b8f6fc0a8485434398212c87bc889fe04ff839b90e6ab2dd1222a4349b0988590735005435cf921d3962e6871249eea36780a6a060e037704f08200a150d0b8abdc344b7812e01d4c078c03ca8f72c0edc84b2742d05425e578d84c42c83dc5451fb1399e5d02ffc797cf6e50eb807dc1edeaf2bc6c26f6ee0a86b97c0ee909ae1acbbbde9edb25d8571b41c3a0a84bda5428c82a5c7a42361302a1af66d0ed40e9f42590b7996b2e06dd43b6236780e24c5ce7b40361310b20f66d0ed4f4620a8489fe028002a787904f64a289c557a0a848ffe07f301e38750e8500054f02a5c7250ef7a0a84854347ff0f3bc7b00078e07d70ea1d13fc09ff028002a5c0f548f3e5def2ed650a40a4ea090885c54328af5a50b540b5703c601f542ec2870e470f21c411b3c0d9f036901c480e12071e0310a1889185c0baf42f09d6c8200a15097a8c89fe04ff81400795e32e01eae210441cdc8735596ebb598200a12110a86bd471ea6a22d8116e040a02068247c1d3e875643aa212c8148e9f5a3c2894410a27018852ca8141b2871075c78e1054242e223ffd6c2621641e92a1cf80eb814410ffc818851e9c8610144821a290ac40ac6067f8173565f486a003520223c133c09ee427aa15100a8a38ef42712584c088004e5629b04015e8f21041e8c426b9de541509147e0a3e779504015e8b21049e8c41509147e0a3e773909ae1cd43bde82a1217111ffebcfa4a20851383ff20621477fa18400c3028904345233fc0d48056102b102b180f1285cd597d25318133c088f0a8c827b91e5e85452b9506514a20851380c42941b030c019790e528da7037205f74b5ac15091ffc0fff474b81da80f2a07dc03f703f993ff21e144a20851380f5a86080310a506c13fc2890597c830b80c3028fe0345254b50f448cff02d6011041abe45fe2fba15720b8a86514623018940c4c0c4f07f7015090a86bcbb428c828fc0a3a38f003fea1ed91e8c8bff0326a14c809886ec27972859e720b054343fea149017fe064e4723a1b440e3a208a1d6c87ae82a1217150ca289fe04ff81400152e3c931e52218940c4c8fca080285c551f98efd112de04b8073383a980f0c078c62730400423e211f511bc046d045f8835c2044f2250c020e8e03b281e401f2c07d803f503fb8433e3d5a0ac03c7745f38f2080b3c3c1d1e090571862303a5c0ed4079507cf01f700fdc0fef10cf87ad9e0c0543868706c89e37a1cf80eb80f8703ea81f640fba1ff91e9d040142422150d78c28410043b810f01d1e074c073721cd57774855202aa26108200a12110a86bc4d420901250092a0766076b01d5973dc855807ffacb9c0c34208a480624f410ac20b5f0ebd05c54328a3ffd78443c3b462301894189c07ae42b081678721607e5423ea822908b8071c4a588b1e8587812110a86865156e48f0c10b5407a95cf8215600c344032785a07a51daa879882a1a7fe51f3c079a5407a167849eab90b0290011f111bc1ee20f0c078c03c881e583ff23bfe0800859e127aae42c108c11f20a446d4a0e1c871046cf01b480e24ead20800848347ffa1ab10d5c8d5e513f233fc0d06068506938345c0d24047c441fa1e88200215782e2419410ffc057a457b219b830ac15480aa88fb2161e320d4a20851380c3031730c43054242a1a17111ffc3bde42ae817301cee0f8607d303e9c0fac87de42830149017fe38df1d6c22d1c1dce84ae1d699e6382a12150d1ffc11e61de501fc00e86076203c683e3c1f5c0fce03fa2149017fe3a8a44ff027fc0f54bb591e7d040142422150d1ffebbb5420881258125c0e66074701d390a480bff1ddd0eb2d0b426fb60a8489fe04ff839b976b21cd6080085435dce210180e5c0739039e01d040e9a852405ff8ee9c1cbe8b4762eb0542423c812b83bc43b9d1d6c227f813fe0736524f073498c60fff82422150976c685981dc80ee1d1f0e0f8e024901f41168e3b881dcd048442a1216980faa092607efa2d1c1ddc84ae482b05425dbda11e4095c3b804ef10c628f1cc1db01f7c0fde058786df4db5c95a81fbc054352b501df10964201207ffa90583be4150d1ffe8ae703be2291c44468b0f0cba018680da20dc6038101c741c9e0ae653e13b5103b601f401fbe0fbe079701ff00ff03b5858493b558279280f82a12e22913fe3d1e161e144e0a2087d78f72c150976823b3842a70ed211d6c0f0e03e101f51d1fcec6817fe3b42475f83c580f8ce8fe762ceb420a84854343c203e1c0a480bff1d88227f813fee2ee0a8485435d96212c84c561de21d4f01dd00eda0bff1d6c227fdd4141509763a3b1844ff027fc7642854343cf21ea50a480bff4fcf0bff02a1a149073dcc5d60eb831011c34077482d301e29d8acec50762a875262eb0bff75b10543510ea1490161e718e0908854242a1a17150ca28ffe0293014a814ac052c039c839d80eb0075a07c303e380f908f9607cf0124409243a3f08f30e3c00a48079a5219041dd717c06f9437d237d91bee8ee646cf0367c0da206d2037801c483ae88e47038f01834193c8baf4320817c417bc07b844fb01885146c07a542c28915544843ff875a0873d075b8c5d43eb4150d09641de21dcf0ffe1d65a3a380eca31750fe1040142422150d1ffc11e61d5b221bc10ee043d072f01ce80e8407445cf92e8fc0a483ab90587ba0382a1a12c83bc41cc20a8685247567071e4fb30401424223ff875368458039701d640ec00ec6420501034123e3a3f1d4f0cb9c62d8b03456ef81c755bcc06d13a93054342590778874fc3ff87528874343a50e3c0750432e5710b054347ff0bb68750a3a8d47c7ae9010e2cea29747eea225bd0e2161ffc0fe67507317507ff03f996de43ff862ea1d8a71e0a7ca0a86895704af890b96f441ff80ff40ff603a483b3c1e4c07cc07db03f5c0fea07f607fbae5ad09ca3a4103bd2e96474b8854242a1a1ff8154e055802ad05f7573ce8dc6428e828d80da207b547bf2389c47625f0e1ffe8b0e1d2b23e282a12150d152ee94e0a86a1641d2901491cf3c15090a8685c443ff03ffd0a32054502820e5640f58a890444781a2919fe06a0035201389c79c150d08f2e5f20a84854343ff0255c095c054c02a7065991a4e8695467f81a0c0d3c06bc1d168e79d1fee85250ef50fff42bc02c3874360ef603bc03bdc1dcc077903ba01cc01ddc076e074f82c3c25ec13721d0017139cfa8e8587428874c076b3868873383a99c3441005090885435cff8e1a108220877021e81258125c0e8f03a72e7c90a4a0b0f028282ffc62d89d40429a93d08bc138ca8200a1211116c08b7024a012540ecc076c597382ffd80943a380eca07d86f9d0e971c78073583d4aa03c3cf41005104c075453f3875690158f2f83fea16843f2c1ff81ffc07fa07fb01d241d9e0f2607cb81f300fb40fb607eb03f5c0fea07f603f92e6e90b3039cd1ce7a3ffd161c21641b09b90583ff08a2c7fbc15090ffc09fe0280015383c6c39c1111783fdd47c4b95b05a3877a83ff03ffd721639bb03bd21688d0c44f8927ac15090a8687fe1cc1ae69d156c0ab71cd6a27f813fe054e03d62e5243d0c3ffd161ce38a0b8a8fff457393e88b0b359782a12e68d12ae04ae7297399b1ccea3ffd161c21640b0b399182a1a1ff9cbec15090a8687fe07ffa27f8161c397d42cf093d572164f8a42c8361302cf335c867f21a0119fe068132f5068a468ba33fc0d060cfe069381a45c8c4150d0ffc222f07fbae5ad72f6077a4259386882a12150d0ffc04ae1cb681eb113fc050407ffa2c386dda23bb49da8d26dcadc150d0a02e59e0a8487fe1a47227fc3d0c10010a848fff45870219c474484021cada1400718417820ba93351846f82cd9234415090a8687fe051f81474146c0ff743daa3df90a64053c0be1a157126108ec60ffc38680ef5040142a12150d0ffc0fff433b02ab8445eb8fd43932393d0e528d9e03688369c0dba06e8037701b400dc8391d03bd22c38442420dc53bda120917ce3928451b8d6101efc84760829337150b0233f90d048686467f81a0c1a1c06c6036501af99f2c15091ffe8a3f043382c39c8bc2cdd0e8c10050ffc059e127aa20f80828b90b023e223781efc84c502693904868fa1a4919fe068506bb035782c2ccd72080285c544dfa26f9083013e926050a3f0ef505434328a19e819ee197a0a8485c447ffa225871c2853a027b2279d0bd245ea09cae222090685424547014e8266e22ba0a8684c4029904ee82cd0cdc53d2625ea5c4496169b76b8c6842f86a010c74150913fc09ff03d32a03c79b43679968c15091ffe89ff0220845692228dc6907a155e8368819450db006ec06ef8393c09c8065e43071d679c25b3029c5b0401860f8c3f85f3b3718b0b35a7821a017e5ad3ce259c42c1af942c88d0e0343146382a1a141817feba420f4aa80f0f35040145ff8193941faa0ec421334d88567b8a6824221c491c4ea0f446cf01b440dba070e06e301209170c9125170f054242e223ffd2aa6059a19f2a28dc0ac4056102e6a162018ec05914593a2d9c4734e2203cec12110ca285fd05fb0c5cd210e0e2745c322e1d0da20dc60727b8879c440f4789f186ac99790fff8fcfa12a8fd04b7390da20e27072381715193e8c9e5c368e1d8170c8b8756e021c991b3c0e3737690651438721c411b3c06d2039301c780cbc8cc70c4506514339019c4170c90080c43040142a1a17150ffc05781be721574157c0abf05d703ad81e1c07c207c381f500faa07d803ec83ed90fb807dd040b82078173e0b0f09b90e0ac1f7c8525709304005a4db2f182422150d0ca2850610020c3f926ea1ff916e7278c80da2065e471f8391c0e4c8728464fa36780da40dae037701c380dda153005c3a55d109c80c6e4a30024f9210c15090ca2b819427f027f813fe137507a723cdd0c3406204307019790e4c8d9e0387054c031a61f4a1ffe90411c0a22c386dda585a0a84854347ffa26b80a0c137505870dbb46fac854502a401478146e07b95ad3a1211085a2160442f810c819fc8680434121a1119fe0681034181a140d140d3606a3034780d3a06a506b781a840d6c37ea1bf1224780b723330170d0543430d082290a78062049ab048d0259216021e9c93b1598d8184009e8b307027125b0c5b9888e6063b015a9987cd69d42c08cfe4341233fc0d0606c60365359982e2a19450ffc370742eb031180c4a0626062781968196c0cb703b481e500f9c0fb703f683fb8195c0ff64587815090a868fff45870dda113fc07ae483904d80148e04845bbeade60125eb76a4387236780d9c22126f4b05610fcb040147ffa2b9c0e1c8e1f46cf01b440e02070406df02b98090484656f010401424223ffd15ce06e14371237191b8e8d9e06cf81b440da406dd038701c140da0070305c3a884815cc0482424e84e7908d0041442260215c2c1412116ee8092f4370a37191b3c06d1036e81b4106e412116eda20dc447fa1b39093a0d9e272b0dbe43688387c170e85b0482f048442a12150d6dda371b03fea5858148e05061ad3a10b442c0885f067f21a010d048cff034081a0c0d8c069a034a81b2832cc15531b9da36780dc2373c0240a1b791b7c8d9f036881bd41c3e0b8645c3a16e4125e849d049f0cf95143cdcbe11aedcba09088542436e81c3809048b8645c3a16e4093a139e59f2a11a40a3c1eda67ca848442a12150d0a3c0a3703db23dfd08ec04741ad8a4e50125e86d109e2a4b3d0a7807ae422490a482422150d0a4a064e43912391d0e4a8d9e03688369c0d9c06e1070f81b80170c8b8742dc824bd093a22120905054343ff0cc9c0ff40ece03c903c981f2e07cc03ed03f581fae07f503fb0cd590b0a34301b768dbc81fee85256b0f0543464705858148e36756dd706be50b321648242215090a8687fe07ffadab56d9a8504028101e850f5884411b0928639085a2160422481a096b44b630034181478146e069503daa3df92020b5b1423a0126084cc12110a8487fe07ffa419d0da20dc606fb0387c6b4e842d10b02217c0d00b5a25b1801a040a980545028f028dc0d3407b547bf2d77908e80441044f86a01125e87a15a81a1539b55b5a79a8184818200a15090ffc042d10b02120519fc8682434321b751b7e8cff0341834381b3c06d2034501b180d2a06ca035f01b380dc20dce06eb0554c6d08101242702da240828898e03daa1479b04415090ffc04d407bf228dd9f2c12110a8687fe07ffa2a980a08050203d0a1eb1088216c310c724041088c04982961054242a1a17150ffc0fff45f38d9010aaa050402810137409bc07a143d6211046c24a18e50b02114008920cfe434121a1919fe06830687034bc1a8c0d56035901b180d2a06b0036501af820208572024c0297c6a7418d30b6bab7311f8e851e02f281ed5175e8469031a01209143e9ba10dbd36141b082d69d42c08cfe434121a1919fe06830687035180d8c06ca035f0554c6c56854243ff0d68908ec0a371efd054242e2a1ff81ffea0f40240a36fd0da40dd619f2a15200a3c0a3703daa3df909a809be4262017800f428baf4220817956e6410b5ad3ccc959a3c3ffd0882d8260ffc0fff5ae601e85088236071b04016699614d6890b0410050a84854342e2a1ff81ffe8ae7044f01478146e07b547bf2d6c50da206d806e3037d86bbc0481436ea1b791b7e8d9e06cf81b480d9c06d4037a837580e300414446782638137c85ee030022ef8177e0a1f420f22998222c12110a8687fe023a024bd08cc0a661ad3a12090ab8885f10c721b750a780d9e03d621b3808924f160802848442a12150d0ffc35a5428f028dc0f6a8f7e4299013106b5835b14368837180dd80ddf06fb0139009dc855c429e824bd08cc044210b504828200a1b401b7c04144467848282a1a13480a7809be5011855c9acc0cd1dacbcd68842c035986b2d0cfe434121a1919fe0683068701b180d9406be0aa9b3e5999281668c2e416686b12a160467f21a090d0c8cff0341834380d8c06ca035f0554d9f348590668ecd720ffc357b1fef09c668c1048442a121ff8119e046503daa24bd0a3404741efd048442a1217150ffc0fff5a4d01eb1697e842d10b0233f90d0086824343233fc0d020683068701a281a5e0d46034d01a941b0e0695035081af832cc352e03d0a11042d861010424c0297c5b9885e51a9d08ec4175e98d307e3a18c84342b543464fa1b440e44872546e3036781b4e092f436701b8011ce837208028632064fa1c890e4a8d9e06d381b380dc0cb92090887124713a36780da206dd0387037180904892f422e016e50b9c10050a86865147ffa2b9c09ca050402710d43547628bfe03892389d0e2aa0f446cf01b441b4e06dd037701c641b8c06ec06d30120969dc04e4020a21314106c09df42772333860f41ff81ffe8ae70833a1b440e040706072782b9869cc6862080286dd46dfa36780da406ce06eb01051098a404a080284091a77012050dba8dbf46cf01b481bac10124270213194314120d090888d70473824bd0930048e42249a798200a1945698ab4d8064f2327d0c6034d3432f283d10b70067102140215c2c2410050e48a0fd436902159115c10050b8a86514318018c80cbc8baf42dc030d80ada063e02c223279085083f60ca2a0ec1a5223279193e863e5c0f05434328a1ff8479ab48e441f0141031a60fc75a5608ec420cea0ec1a5223279193e86d1031f018c0977c10050e24871546cf0369c0dba0da6110932e482e2a83b0193e863205d7a1c55507c8da706d3221284cb288382790150d0ffc050219b98d22c479a883e0c6983f1d691cb3ac674107fe07ffacbc83d0c1ff8085a2160442f833f90d008682434221a1919fe0681034181a141a1c0d460344835bc0d4206ca035b01af8138c346003d0a1ff81ffeb4530833a92e10da206e846eb236780da406ce06df81c9041b88c9f4d0c2ce810c6008e720e30483432823ffd088221271559a86390caa856a031e8225d128e04a168750483432821ff81ffea3b143892389d41e88d9e03688235c0dba0dc602412d0dc0f42844110938aacd431c865542b5018f4112e894702ca216550b321622090887fe07ffaceb111ce092f44671a188241a12110a84854343ff013f813fc09ff028001538153c054602a482a5c0f5887a145238cf91085a21604228810c819fc8680434121a1919fe06810341834381a6c0d4f036301a680d2a06ca035f0cf981feeb37319f48cfe14762b3ac43892389d41e888e706cf01b440dba070e06e3024bd09302153091d07fe1062292e10da20dd646fb01b481b7e072402412327d08b806280fe2814343dac1711098485c62625161602cd336282002ced517ce20c44368837d86776961642cd02fb81aec8d77435ea33fc0d020685069b0353c0d580d6f035d035380d6c220d4201013080a8687fe07ffa2b580ac205881122a18f0191e0f7e4507814f0142e055c429907b583ff03ffd1feea3e259b9820f99d6c1ff81ffeb37107fba8f89107c337319d60ce80d0c4150d4762b38b43892389d41e8853c023a036780da21071437ca0098328a3ffd15ce20c44fe00327d0da20c9e4318037180dcc0dcf0379037d80e0407060727839580cbc8ae6031f231f82a1a3ffd15ce23b145ff017f00e248e264713a83d11b3c0d9f036881be40db806f106ff81c140e5807020727811e115cc0a7e46d923b350a023b182cd0cda51aec9fb6467f81ab00ae28ad741bb335c43562357919fe068503648363c0c948c9642e2219410c720c764bd905c447ffa15c5441a8ad722f529660c95102a668b05c4426d226d9099841fe0800854247ffa22b9115e842002200110453fc851c2fa906ac50dca01e82a1a1ff81ffe8a47110906861080284844a9821c391c3e8d9e036881b841b7c04814241211a0119c04144473892f824221c391c3e8d9e036881b841b7c092f423a048185878cb81977c120d1ffe86ac4357233fc0d060d27068b8659827104b460b8884d145eb82f580b8c05e904c30cc2c09c404f64224823981ffe859a0593a15842c443ffd088209cf44f3217187ffa1104113e434a0b340ad60ae30fff4ba1a21fc08805e122f0404da51d30265865e010020d648d66467f81a041a4e0d160cb328908220b27b91d308eb82044150d148e05060ca50cb8d20ee86f9596a0df683ff02c3c767c1ff995ec4df82414652865b6144e658d05434beda291c3b74150d148e1cc20a869761477721c391c3e85060259036780da210674389155e82a1a5104289c16614b0981568096417dd476fa5578dc64150d0a0c0a470aaf1fa283ff0cab4655e32b1195e22c3c3a44150942d22164195a822bd65568548634f05424256815280a98ca460ffc0b0f1f2f07fe05878fd683ff02c3c767415091ffe8b0e0457a85a442c8068a468b2345d634e8cff034081a0c152c0a5f0297014c00d4006c906a381b141b1c160d04e30862c64bc7a3642d2328b10b20c69d0cec168831a61f120800960d0cb3285a446bc8d27421092d583bb2168831a63efe080088df0210a46d874f2168831a61d76090685424328288bc63cc8a4e02a502a580a880a5f0297014c03c6c08af4345234591a2e8cff034081a0c19fc0d0f0693835d80d9206cc06b301ab992e43f396de41711422e3ffe0a8687fe07ff0c90d0b4c074203b003c5c1f1c07d407e721fa41fac87ed07ef21ec95f14b1e20587829180c10144e0a208c5cc5bd0c5ca0ca087fe07ff03ffd0caa86691917211601cbc075103ac03ad81d7e076243b203b390ed20ed745878c8340ac21d760800848342e223ffd6418321d024722b180ac41a5102042173515ae057142f3017a0179cc7aa0ffc0ffe07ffa21bc0e5c0732039c81cf00e82074343a301d211d2c074d45878c62d0b42c7d20b8887fe07ff03ffd0b300ac602b10158415bc05cd58f9221bc0e5c0732039c81cf00e82074343a301d211d2c074d473f22c3c289c14c663d104004241a123934a204084b47217110bd2aac60ce089460849144118b9951987ffa2c386306859863c3318a1fbd0ffe18e601fd11dae0fde03a683e7c42c831d60457ac7558d3cc7018d8c3ffd115e8d1643408351c5a400561110c875bc3be43ff81ffeb18a18cc0c6340a848ffe18df83e3c5b7884ae0777a634d10cc3ffd0b420b4710e288590636208af468b2c69d0d020d471690015843ade65420a84854343ff0255c095c077903b701de90a0c0b0f343d040047ffa1a291a2c8d17467f81a040d060cfe06a381ab85b988571456302b5c204410010906854247ff0116408b4076245a383a79095c142311ef074342d08158473f43ff81ffe9dbe1f9d0483424481228161e68360ffc0ffe18b4211601cbc075103ac03ad81d7e076243b203b390ed20ed74587851058b645a302e2c19452a329542461f2199018cc50e20a86852405ff81418e32417150ca287fe07ff0c5350c4a0626032d02e78195c0ff647f3a1ff50a868fff457382c3c0a480bff0283019391c8c8e4746cf81b440e34071d21cb054343ff03ff8628c87f643f8a2c3d6e2410050b8a87fe07ff0c4d112de04b8073383a980f0c078c03c723c991e5e8543429202ffc28ac7fda0800848342a1a17110b8a87fe07ff03ffd6220886f021c810e80e5c0739039e01d040e86874843a6a86750d148d16467f81a041aec0d470274a18200c1405cd42f282c3c39940baf42fe81418f0a410050b8a87fe07ff0c3cd157c0abf039f01d701f0e07d507d723ed9173e30ff1f7d04790ef11e4785878150d0ca28fff4573814904008050616f4078513c6413753c49054343ff03ff861d08fcf47eba3f7d161e1761429201418e31cc14117ce309016ea022bd0d148d16468ba1a3119fe0681034181a1419fc0d0f069381a640d4006a406bb036180d920698069b8351c1b2e0d3e06ab817150ffc0ffe186121d080ec00f8e07e723f5961023f7a080085434328219450ffc0fff56de2b7316122309245ff81d241d9e07cc11f1210080a480bfe11d8a1c491c4e87144a27215841b3c06d1036903f1d0dfa070806e30393c1c1e17dd1849827180f58a1270281019550cd22133432f216f416dc063002c51d9c8447ae0683ff308d981c054283ff0255c611607d010020ff782e2a1ff81ffc307f183b21d080ec00f8e07e723f590bfa0bf63ff707fe07ff01ce80eb20f8f47cba17f417ec0b0f20690400432823ffd32cca1640693a1a510d2a86964697233fc0d0206830342834380d140d4606b7835fc0d6a06a206cb011555b988bff11f122b5c111e0420041f827180ac2212702c4019550c7a0595433705ec824221ff81ffc302c424b01ce80e84074443a4a12400e9ca164181fa65991a4e8cff06a3303b8457a34590d020d4716e622c3c0bcac0d23a821d06428e0c0c564a4150d0a0c0524602704004241a15092f042fcc3a0d0401424221ff81ffc300e445b022dc0928075903b003b191d9e891f03b628590161e30120457a34590d020d4716e6217943c90141e0e319c7782a12150d12ae04ae5bc5054243ff03ff85f8807f447ef03e7c0fa00ff750b20bf695fda889610cea85c40d148d164346233fc0d020685069381a900d920698069b8351c1b2e0d570cb30bde10a8a1d065d99065050c3822bd40a2868a468b233fc0d020cfe03500359c0d920d4704e30849c09d2865543088bdec20042c3c2882144e17eaa255cb604150d115e868a468b233fc0d020d5f06b3015c8b6c4265c0a8a04d9425e0102115ae088f17ae2c7782002120d0a8485c457442bafc5ba808af4345234591a2e868c467f81a040d060685067f0343c0d100d27034c81a800d4806a606b3835d81b0c06c9034c034dc1a8e06a806b301b141b2e0691069f0355c5efe978216e1850310b9a8545028e028f85f0a8997026ca12f008108ad704478279d2d1c04e617c50bd702474120d0ca08fff45a7016a4577c150d1ffc2c9447c703f395b941ea20a84af41428c815157b7c7b24081084485a13040042e2222585bd60408567101735184c2edc13dd04004241a17115db42dbc56e6217940b8c2f5557af8123908922edc04f727b24598e102208008fff4d83219411ffe888f04cf027b95dbe146b59a5054248f302718139e84e943040bd215e940986428e8552177cc848c3adebbe60906848e4250091083ade1e1457480ee682002120d0a8485c443282bbc823cc205904e301735424e09cf4274a179412ec060817858bb685b788655578d0154119ae2f250247212913d92047108112f0e020021021130c954803170bbe508bc050c447b22378507c120d0a848a77029c81239141e2f0e04c3255200c5c2ef9422f050c82600848c297e785208008fff5783a1120d834bb685b78af0309849a5182002120d090a08974201020fc130c9548177ca117847b4150d3c288ee643d2a1f150a4a1bbd4115040047ffabb4c5db42dcc56a48120d0a84865047ffabb705dbe0655460b0461d0b5c06600247214e82a8415090c240a7613dd040044cf23b482a1a3ff81f1c0fce4587814900a0c7e0a09068650444b0bb31169e05a91112057a82002120d0a8485c4432823ffd3d92040856f5a2a3c0a740a7616fe048e82a12150d1ffc09570256812b85d5c852607c7a87150a4a050605879fa28345233fc1aec17823f63054347ff0ba911f1c0fce43bb214940a86850605879f9d87ffa65991a4e8696467f81a140d140d460351011552baa09c60274a18200a8691e61747278511dcc85250833a5edc83bc150d1ffc0eef43d52149455bc419e0800854242a1a19410ca287fe07ff03e5c0f980fd603f928f8942c8083e02010b97912ae04ad0257065990ef48d27434b234b90a4a0cff0342834380d140d4603510365808aa93f503d622718424e06554281083b020ce86695c19040042422150d0ca087fe0457a1a291a2c8d174346233fc0d02068303428343c1a4e0699035001a901b0c06c9034c034dc1a8e0d97069f0355c5c4a888f021004f855b9887ac502c82718093005e504e7a849c0caa86691714026190a4805020aa4075bc1f8e877a50d0a12c80da20dc6089621338ea0874192770b2520a84ae1e4ea0874190a8a051c16faac9482a1a19410ca287fe02920b8180f58a05904e301408424e06554334875bc0ef484b210760419d193e86d10c698393c1f8e86300cbd2df542a1217110ca08fff42a282a3c0a740a760808219552adc0c16148ea331909d48bb75681065047ffab731133c09ee43090b31c0caa9010460b2cd282e223ffd59e645ea0a8685585b9f04014242222d8116e23fe1d3e8525047fa1b751b7c86e046cf01b441b4e0726070f81c94170eadc0170d048342469ff182f405cd82a1a4aa50ab4743209088e1f3f2b05c455e20fff82819ff982a1a1715174c0f574281994a8283194a87ffa1828097a13aa0ca28c9e464fa19c902fc15090a8687fe07ff03ffd0fe207f247f381d101d8c078e03e403eb81f9e2c49428c815340a8a054816382110458ec2cc002830b5a1146e0a3f028f01ef11dde8f6656b98b5d43c6c05c447ffa8590115e868a468b233fc0d020cfe0350034dc1a8e2d7e16c2a7b242036abc442e221718133c098659fd054347ff01ea9138c053c1111ab5f4274c7b256bcc1820542286d102ab2067880da223c40b209c632b5054354fa065183932393d1b3c06d1037401b4044241012427022638131ea1fa1ffc222f03fa2b4753c6c05c450b2022bd0d148d16467f81a0419fc0688035001a900d9206cc06a38b480410885e502f401798179c2d334223015e008008fff56a42223cd834120d0ca08ffe03d5227180c3421270274a19550c100670461fa2d98128e0e37444ba3678107c0b1f06ff015b91d0c15091ffc09ee03d52271809d289cf4304025d80c340c3f438ea1b440dd42223089223bbd09a40a360f7905c447ffa18291de43ff859e207aa4f1b022bd403c20904345234590bca0cff0340833f80d400d4704e3013a5139e860804bb2d0787ffa15a10c443ff81ffeaada030d030fd0ae2859802b086ef43f0c229d0d148d16467f81a040d480d7603648351c13dcaccd09d5099e061309ee87ffa2c3842c808af43452345919fe0681067f0343c1a4e06a403648351c158cb37e1ffe860a026084ea8200217111ffe840844478572c090689ee5666813a926248ad7163ba19411ffe861206130ad1032ac19411ffe8c160305019550c2482120800865043ff05a3915ae084602b4957a82002120d0a84865047ffa1470147c0b0e10b2022bd2f04068a468b2b25119fe068109da833f81a1e0d27035201b241a8e146a026ca12f409782084420422b5c111e09e744f72109109cc061206130461d0caa847102d7048e8241211d008cc24be0800848347ffa2c38115ea09043452345919fe0681067f0343c1a4e06a0034701a601a8e09c60274a273d135e04bc020422b5c0ac205760463824d834a2168e091d0ffe07ffa2ffc0fe88b0e1626186282a1a3ff81e7c8505162a03ff80f54a95742a123ff817fe155e43fa21c490e2a8a37051f814781b3c0da703de23bbd1ecc86e806d30134809882212137d0fff4587085905120868a467f81a800d48a3ae1ffc0bff02cd07f487ffab119161c85920b888fff558d213c856728441160dab0f50bd051c23c6c04835448252540d148d164346233fc0d020685067f0349c0d480d5f036481a380d300d3706a3835981b2e0d57160f8b0905844123a0a848a5f56a305c449de21798a384120d478c2b6b09de048e82a1217111ffeab3b15caab02914be2bc944478279808009e3614482a2111a2c868106a3a17482002120d0a8485c4432823ffd57a485861011222582f5c068a468b21a3119fe068103428349c0d32069c06b381b240d980d4706ab812390a742be402a8214c00caa8c2702da812910ce08422028882f58268c15090b88865047ffa2a5857b28c1603050195541088bd75247040042752af4c4108899e0417901b82ee85c48241a15090b888fff55dc22a585782048e42248229d1a2c868106a38af080b9a931228cb099e577b0d27467f81a283c6ca242114e868a467f833f83d92406e1ffe8b0e0241a15090b888fff544821a291a2c868c467f81a040d0a0d27035201ae41aae048e4224814e80aa0853015cea1828139c208442f484f687ff03ffd230e8b5e42b202b1c5108899e4109048342a123ffd161c28904345234590d188cff034081a1419fc0d2703520357c0d92068e034c034dc1a8e0d66035c8365c1aae2b6b0247211240a7413bc44f3aadb456e6055044e7158b832823ffd19ac0655460b019808c3c171156a43ffe08008542432823ffd14be2b51444b0ad5c2adc0550449b229d80caa8c16027527884198c841602b081428463c15090b888fff4547827b9184c45ea0a848fff42b90ad0d151e2b4a4447a85a832823ffd13dc8cd6032aa30580b5c461e0a8486504b088fff828509868241a223c089213bd20370fff4587140c82a1a3ff81e7c8505158d8150d0ca28ffe07ffa2c3853fea8905110a19e419ec068a468ba197919fe06830727a33f80da206d007138557850f4a2120777a16790e442f9d4abc150d1ffc0fff43d52140c161c0ffe100f0a848445e07f455360a7fd0a848543432823ffd09ca04410a06022bd0d148d16434622ffc0a480cff034081a1419fc0d27034c81a700d4006a603548359c1afc06c9036601a601a8e06b906ab82718424e06555565a2a5819ac066a1025a13a5139e860804bb0ab6d09941124437521b440c34071d187f05ec4200a22780c340c3f438ea2b5c0da2101b436b01ba844462194420a826fd109c21ba0a848ffe155701868556685e51514015091ffc0fff42a82297c556a05714563015840b301a5103f0a562d377a0608187f0fff456ba85a82e2285187ffc171117ac05b40ce104004241a15090b88aa96554e8154114be048e42da811280948842204cfa13410a2205e90ce1040042a1219410a720cde151ea211c4cfc15090ca0aa0b05070aa340aa0a04b466f015a151ec10010906854242e2214b40a880a5f0247216d4089404a4553d819c115ee85ea0423017354200406e0800854342e2219411ffc0611033601735144c210003de210210a78046c15088eef82e2219411ffe8be714f921104115e868a468b2345d0d188cff034081a0c0d0a0cfe06878349c0d4006c903660351c0d220d5704e30849c0caaaa151042217a0179e05e605e7015090a868ffe02920a8b1152c04e9430401868187e871d43688888c489c3bbe0800848342a1219411ffe8544053b8337c09d289cf4247215e515ee85750224024d9082c406e0a848ffe030d0a87d0a8805390274a273d0f78860804bb0134832da30fe0906854247ffa15410ce08a5f02472251c128c042450b505c442ec82ed8274458594d4c150d444686d106e3037d851041572080085424328214b80aa0a04b44e7a33780cda04c002f6215b02044a7b54f94120d1ffe84da434f24de12f9a8cff024285cc910fe69460cf20cf60cbd0ffe14ab8f3e9496018810c1c86361ffc0bff02ff055790fe88e264713a367c0da2072c06e30393c5354a8904345234591a2e868c467f81a040d060685069381a800d4806c9034c0365c1b1c0d5702710554c5382a8b74241a15090ca08fff429d029d8091c865542200a46548ec120d09088542432821945516e8a6e029d029d8091c8655424c032f8125e865e54d58a2c128700b770330819d518de1922112ca0de403c059a07ffa15c544128562056ba0848200a15090a868ffe07ffa255c095a04ae054f82a3832cc8eef4693a1a510d2a86964697233fc0d0206830342834380d1406c6035281aa80d0406bc03510365809c40bff0523855790fe88712438aa862c161c0d9e06d381f850dba06e806d30884852ba09be42650a5940f78a8b703d52269808288468023f2120911ae0598028a297c064b410051ffc04d2026a01ea9082895d4420a93f58200210051ffe84c5020a220f8d83415090a868ffe07ffaa4c90a320b0e10b20a535095ca4e60a84854347ff079200fe897de03de2a4f90a440a4707b323bbd50288a6f0267285882a1a3ff80a202938140a0291c777c150914de285c09daa8ea87ffa161901143ff851fe07aa44d7280f830681324278c12110a868651429a014d4125e865e422682ddc2c1c194119ac0cd715ef05c445e782f5c26d415091ffe85ae029889368200217111ffe8562041701735133ca2120caa8a76061384f68241a15090ca08608065f830fd0aa08e37438e214e81b3c0d9f02472375c1b5e0dde50c9057851f10651430c050e10cbc860d142a072682a1278d8276a2164147522a3832cc8694434b21a040d0a06a503510138945bc120d0a8485c4432823ffd5120868a468b2345d19fe068103418343c1a4e06a0035201a980d92068e034c01ab809c40ac602b101584516ea88442e6a15100a8a053a0537829d8111e099e056b8a2c1091c8a0f032aa109109ea8aee02bb019840bcc288b049b27f1c0ae2847a118f05c447ffa2b180ac4288442e6a223cfd64120d0a8485c447ffaa2410d148d164346233fc0d0206850563015881a4e06a003520357c0d920d6606ab8a2110b9a84e202b90223c133c09e74547814e8091c84400ab70aef87ffa4b58abc48849510490980da10542444782658433a84da43452151486ac8eb880dc5e0826d412110a86895e0258092f8200a17150da00e2750bd040142a1a17150ca28aae02ac819e419ec2848032f21c991c9e8d9e036881ba00da00e27027021385175e84d648dd053e0cbd04e4024c1d678200a17150d9c0712020a213585d7c225850b2808a158c406e21aa1a2a50a4a14e0b8a8c2e0fbf9438892286228a1108af82a121a290d18a824467f81a1414bc06c906ab8554c2a8413180c1a04e1437421ba51b3c0d9f06eb8377809c8277a08028712438aa36781b4e06e806d31a538241a15090b88865047ffa279d09ea8544029d029d8184c048e432aa17352adc060903148cc69052a50c53ecc120d0d148d17467f81a0c19fc0d2703488406d091c88bf3bef0401471ba8fb11b3c044240210fff45870167810ce26c449eb054242a1a19451ffc0fff53f3a88850cfc0679067b01fc01fcc074303a201d881d8c078d07c781f200fac0fce07e7819790e4c8e4f46cf01b440dd020c410ca23bbd085a04ae051f82c380b3c24f5441f09b11363e794e0802848447ff09e384c1e88b6045b8249c09280495076321028081a091f4fad05c54310a9dcc3114150d4f788535138ba82290ca28fff4573838dd0e38871d438f236781b3e06d1036901c980e1a0dbe03880197911fe85a202d902c3c0b70170a0a86865147ffa2b9c113c241a4368836f81c7e2791447fa1688168e061a104522c3c32e80e37438e21c791b3c0d9f036901c040e4c0daf06ef01ca81bee0ae60221815714c308a7f0263013100cbc86360307019a109e085bc027c0583844f01b5810dc9dee0a8689570553815584c2c0ffe13b8a10b44f000ec603e403f3c4d6a08671ddf0543425909dd04ef288671d3f06ea07139a5990ca21b441b8c17dd44338ee684338eee8306830bc5d7c10050a84854347ff03ffd4e9c85a603a083afc0ec20f1603e303e9c1f9e87ea03f7098ad09640eee451f82c380b3c24f5441f08229161e1a6a4f29a1c710e3a84c5020c0367c0da20dde4c310ffe13a4a1d801f1c26b61f9d048442a12150d0ca28ffe07ffa9c9d0a4c052c039c81d600eb4078407c301f211f2c0f9e02488124809640ee6458709ca1147e059e127aa20f841148b0f0d352794d0e38930a27fb1dd10fa10ffe139109c7d0ea426b60f1b0ffe022c09ad83b1410050a868ffe1386a3b190814040d02590227841148b0f071ba1c7534e20d9e036881c480dac79261ffc26b5137329ad81f1e07d602a1217150ca28ffe07ffa1fc01fcc07430777a2c380c34044c1359a794d147e059e0262893d54d8884d2089221ba10dd49a7146cf01b440afa071203930395c0e3a17c8187f0b37417f0ffe137101d0c1f1e9b6a2fba86e146e3236780da206e80713898950ca43ffd161c054247ff09ad80fe00fe603eb03bbd4d668a3f02cf093d5107c1e53426289b110a2004d2089225d6528b01ba21ffc07bc52922237808f88d1f4693233fc1a1c0d76036481b202c2c25f043f724493ff3054344af23f78242217150ca28ffe07ffa2b9c4cbc86d106e30377c0de40702038301c741c9e072d1052a5f7415cc061a0777a1fd1187e860e0306819794cd821a3427ea7a8909d804ca02690269c134c0d9e03de22ebd3ca687220713210541b3e0dff1340015b80b088b770497a99d8093099fe16ec9136166c04701205a347d19fe0cfe0687869440848406e0ca28ace02c2219c8193c8598023802b584816a4f62037048442e2a12940898057d0497a794d3aa40937026282ebd09dc871244f791278200a1ba81bce0def0713838bc4328a64b42128794d0c3404c5020c026fd411089a704f7818343a5e30fe0802854242e2a3ff84c4a17dd0777a18684c6684c502630131009b81e5345d7a14201ecc8426042782f990a3a20e00637892183de41005137ea08844d3018343ca68c3f420c23ec82a1a3ff81f9e8fdf42590778877741b850dc48d9e06cf81bc44c3609bf5044226980c1a76060b8a84c6026e17b6904421834278c100509088ffe043b810f00e88a3ec41150401424223ff84bb68877021e010f4087c0496049701d1108182434436881c012fe413180c1a09df49858622830d02c3c41149974071ba160d399e8d9e05b701bc00adc89a72ebb05c44328218e818ee0655431485cd8241a3ffd441a9e804224035dd0d788454434081a0c0880069a034a8123908e26c621ffc25cd5111a1b441bec071d083b8974941143f3e4998a4d6126f2884949601c560908865152dd214a814ac052c083ba1be50df48df646cf0367c0da206f006ef01ba8432893fd0eb91e538242215090ca28ffe07ffa96110b4c05aa05ab01d041d7e0f1603e303e9c1f9e87ea03f703bb9095c0b0e04338968d48361baa0a8485c447ffa9621147e059e127aa20f83ca684c504dfa13481eee88de023e2347d1a4c8cff0687015881aec06c90364017352c2c1553063b864a87efa798c0b82a4430e21054247ff09331085a24d60f1b09589095c054e03b683bbd0ee40776074f0397c1dce0ef603bc0859032cc8d27467f81ab04ad0077c52532168431a665422c2c24a442cc088940ae28ad646bd0ffe12af89570777c3ff84aa6878d52a8a4fb82a1219410a8c054905132285d0c740c560cab254f4713a1b440c3491da080085c4526f21b440da00de706f78385c0e2c055e07ff094d44a70253f129ea93ec7e743ff849f61d0e0a84a533451b0147449f6803e0b30059e1253200b87ff093ec3b1410053fe2250f441f01051098a041a04dfa822109a4060d02f2218a04a2aa4fb07ff01fc01fcc07bc446f011f11a3e8d26467f834381aec06c90364058582aa6325a1ffc24fb03fa292790c640b1f0b4924ff127d8150d1ffc07f4528201ef109a4053c0f378809cbc1c10011ffe8470023e28c8468fc3ff849f607f007f324f58200a3ffd15ce061a0587a4f489550d1f913f220d9045265d01c6e871c46cf0367c0e020dde05730939c3ca68425042785828200a1314083009bf50442269c0c1a19d844f789df838e892bd185e09a7061fa44910c1c04ed431b05434328a1ba10dd48d9e036881bc00e240726038ea4c182a1a1945432886d1037901c741c9e24b84374236780e2424af46178269c187e860e0838a86350cbc8a7e436f040142702138534b289a6026281c5508288da71b4d0ddf06fb01c741c9e866a0a848a37028f01dc53cde1dc2191c249e07ff07fe40c3424764777a1b45111c15091ffc0fff4257081f00e86076203c683e3c0fac0fce05870219c0c342476436881ba81c4e0e47064f231bc404e07bc451b02cd808e02455023e2347d0d248cff034281ad01adc0d5e03608634c360a8ad61040245d8328a1c741c9e0c3f43070197920e2844d436d04c50829047c49ff059282a12297808bc836615ac047c468fa1a4919fe0685035a035b81abc06c10c699b0582e2a1a700d520514426501341137e85e534ab068a468ba33fc0d060cfe069381a44166c87460ca28e4f0396890bc32f42dfc2fba8dc64dc621b441c4e557a21ae822a161e90fe3cde050841c10543455381558096204b20ee8890c81ddc0730074f8743476fc150d40e419460a8684b20ee88ee6863f17a382a1a2a9c0aac05580258812c83ba20b7e076f23a7c2fba8bff0eb01d97826204ee83fea2ffc0a48064d4723a1b440e3a822a0ffa85a10c6987e582b0a21982a1a2d1c48181b6b4553815580ab0196c42589dd185bf9e3982a12150d1ffc0aa702ab08fb0187e860d0f51236780dd023f70777a11f1146c051d03de23d9909a404c4137f048442a1a12c021328312161e652a0f5c87fd45ff8822940521932433e3b7e1c6e871c46cf0367c3d448dde0306942982e2217680bba26da0a8687fe07ff01fe81fec074803a483b381d9e0f2607cb81f300fb40fb607eb03f5c0fea07f603f923fdd0a4823bb427f010010a8687fe028108ed43d6415090b88865047ffa309c0bcc065542e6a18240a600bb609d5040042a121ff8474407ac44ff08eb83d92102220ce93d5448d05c545ff017f05d7c33f90d048cff034181a280d2a13880cb3207d82e221369136c8997250104f247390fff457381c040e080ae60b0905c543ff03ffd15ce09ae11a9a2ff80bf80baf4389238991c4e8d9e06cf81b440df207220378837fc0e0a07210396037180e040e4f0bee82b983432040042a121ff81ffe857811af08c990a8687fe07ffa8db10aa2053c053f8863542668b6e0323019390c6068620a86865142ae214d40cbc90714a26016e04470844d027ea19d5134c0c7e0add054242560659935000d27434a233fc0d02068a03448225d0cec1509468c84ac0cb326a001a4e8694467f81a040d14068910cea15e044bc10010a8487fe07ffa2b9c459a8598116888b74166c059903bd23f1d20ce86d106e301b981b9e06f206fb01c080e0c0e1f0727839580e5a22324573015e0461485e5118f81e8513fe04410457a1a2919fe0cfe360d040142a1a17150ca2a2f002ae214d40cbc9071430e016e04470844d027ea255910ac20ec02b72327d1bfe86324365040142a1a17110b8a8651508aa8bc00ab88535032f241c50c3805b8111c21280089a04fd433aa17c03e120956442b017350adc85d810d90dff82422150d0aa20a7e053f88635125e93871099a18c0119c093f42be015f4193e86685076213b0134c27de0a86a2d9436881cb5133c1ff81c8e1067102f2327d0ef4863202ce8fc782a1a1ff809640b360ef5054343ff089880ef4a2aa455385f750dc286e246e3236781b3e06d1037401c880de20e27114581ff8193e8c9e515aa179443428a2a080285c5508aa833834b29e5344d301094137e84fd45e39bb19146a8a400800854242a1a1ff81ffe9baf02b102b18336604085011233f913fe0a97067f81e85417e8d1f0225011f141ae047003daa79907bf41ff80b421baf1f8f07fe1144a168431a63f1e0ffc0fff513fa158415be0fc7511ea1794434286d144ad1fb644d504004241a15091ffe86ac435723579403c8cff034181a14152e0cfe068b81a4808f8a1e642042128410fe8676080085c450f70fff85b7084cd0c380a7f063f067582002150d0b888fff425902d1c20ce86d102bc0895c3f6c87ba15be05c4511ea2f3808008fff42b082b1808108680434221a040d0a0d6f035d01ad80b1089164280850e09068ffe02c8a2c9d16cc094602db219a5099c1ff81ffe8562101ba821c2fd419450cac061c02dc041c5089a1612090885435115065183ff03ff8293422210fe50dd609c10b8745c327e7d14fc0a7f203b057142b420308368088490ca4150d1ffc067e033e07f48242219450b540b560b830ffe110a81fd10b441f9a1ffc0b4605a387e1882b040187ffa1ab119fe0ac6200d040047ffa88253f68585a080085c447ffa15c5158c208d4204217a819fc8682467f81a0c0d8c06ca0aa9864a867f81a141a1c0d760364835780d90161602e6a554c0ae285ea0c9505620563017350810856a096a8cfe823604b410cec1001090686ac46af233fc0d0a0cfe069381a480810848e422e847d86bb21af10d7c8cff0341834381a3e06950343011f108fa84004241a11b811be048e422e840885678571820023ffd3e466c1a09068542424681dc9095c7fc60800848342e2210e00872074a0a4da19d867f8349ccb34275c93fc1bb00de40df6038ea1b085d7a367c7134150d0c320a7f10d1a30fd255615723ff2955e43892389d1b3c06d1071ba1a290c505438727a0ee82e2a389cddbc1868161e7b960a84845542a7045482e2a557842ba2ebe1ffc074303b1218e836801ba81c4e040142e2a5578d2fc85c50b04150d1bec7f0a0b38556e0c320a7f09f9057415ed040042a1212b40a9419664693a1a550d2c8cff034181a140d140d46034101a8842c009c6022aa65d9105e273e0b8285ac126d0cfe4341233fc0d06068a034a8659822b4804436ec58590d7c9741468701a190b043ffd2e82887f0220179482002217c086410220a868651430681318187e8619032f214d40ab884f921b504844240a120911ae049d025222d982e0c1b851b8c8d9e036881ba0329c419e262405cd430504e8907da83b111dc83f6090887124713a83d142508d9e0368811d4086c06dd06e3024bd08ca120a090885434328a37181c3e0e4f02e0a19790b62108d453f092f9090040182a123ffd0a600c1609d3054247ffa297cdaa41c5541e88da704770369820a42c3c16dc1441097b1551830501774274410010a8485c443ff03ffd0ff407a144ff811043e9e08af42e6a1a291a2c8cff0340833f80d400d470204227181ffe860a026084e88392a7f45076417150ca28c9e464fa190018fc1d83175f0712438aa36781b4e06dd06d320dc858784bd8ab1410050e4487244392a36780da40da70367037580dc00414421b105482a1a13480a78145a15ac82360802a00c082a8481823ea546850b4120d19fc8682467f81a0c1a3e0695023ea1178247410010b8884150262810214110868642ec034380d7c1736080286d003750389c20ac6966080084835057811510d148d17467f81a0c19fc0d2703488102108f8847d423701174247410011ffe887f0d402102108dc79560908865142d502d582e1419450e3a0e4f0310a18890c3255d608028543430d082291c6e871c46cf0367c0d9c13f146ef010510c1c0535026284f182a12171140883ffe0b888fff4fdb117a830d02c3c310c82182e2c33fc36041ba81c4e7fce0b888ffe03f803f982e6c15090a8c05380d4008af8328a1868161e1c6305c3a18850e3a93d0436881990a4b4377c0de40df60727881ad0aa20a7f34f705434328a13f13f9015720a86865146fb01c741c9e055c461fa299cec14199032f417151c4e0e4705d7a190064f415091ffe89ff022081828115e868a501e0d1682a1217111ffe87f803fe081107a3c15090b888ffe07ffa1fc01fcc0f3e44ff811042e8208af42e6a1a291a2c860a067f81a040d400d4704e31fab8200217111ffe8cfe06bb010210aca17360b888fff42b1015a43f6c17361ffe85a1225d13361c8f0470144f05c542690190434aa26fe255c37da1ffe9e5d4457a21fcbcec3ffd0d5886ae467f81a0c1a4e0d170f2e822bd115c935302201a5185a39e3986cf01b3820a43ff80f789e6f1ecd043509030ffe0ffc87f4829a855c85878186832e81ccf3dcb05c547ff02ffc0bfc0bf703fa21db00e9c0fbe05d7a2c3ca2742c3c0c3414410c430ffe03c722c3c954c2ebd134e26fe09068543432821ff81ffc052605270293c0a500529039d01d640f06078503e081f080f8c0f8f43e481f281f2e87cd03e701218121e06520653019f83f200772425902c3cfd4c369c086a06e0090305434328a13480a78055c427ea14d4ec1434dc0d507ade0a86853203188157114fc41c6080287224392236780da406ce0389037580828843634b3040047ffa1af91a1c0686360d0d174ba921a0c1a7c1309136d099e13cf0fff422084e988f303ffd3f4a85a234270543452387e843f36121225ec557a0ce84076211a85ba25b7048445ff8419d20c286d1070f82e1d3f242e1a170e8b864826a12a80b7442360a848543423c87b88161e1f81428c828fc1f3e850605ff877883ee01b6b0a209c6487ffa2c38fbe41838175e93070c45054348f307d941f3e9de20fb806dac28821c54081a217f40a4871920b30144e0a20871502068859d02fe81f112a328621430c14c682a127cf113fc059e0fa387d3c3eb67d72283614470c4516163ea90fff435621ab919fe068308032345c974417111ffe857142b1015a82e6c10011ffe8d76435f233fc1a1c068a034312e982002223c115c868a468ba33fc0d0606a403488279d084411f20a8487a4430d07b950b301efb454f07c793e5e961646bb233fc1a3e4f8a0b888fff49f12347d0d248cff0342815881aec0d5e02e6a2b5c2b8c10010d2206ae023e221182b8c10013e121f1a4f7a9f118803233fc1a3e06ac0363011f12c2c064a42c80571820023ffd10fe0454444ba1a2119fe0d1f3de5040047ffa35d91aee86be467f81a041a1c068a034481a18112e0408443f8454820023ffd3de21ee3443f822bd1a2e86830348820b823ec10013dd0961646bb233fc0d140d1f0457220fc23e42b5811be1e570ae3144e0a2096558991040087ffa1618166c054242a1a634c3d968a97051f83e7d0a0c1de20f69a1a2919fe7b321ffe88ae4457a2258088207a44f368799867f1d7b8f5287b21158c3ffe0a848fff4f5b279b919fe068d068f834d81a9e06c40d09211f513fe05000232215880c5c04c2142f0542423e2347d0d228692467f81a0c0d0a06b406b7040191a2e0d5e0360879d50a000569360b1e7b023e27a7423ec17150de0071205d7a30bcea6c7a2d0a121e990f4604648346a1a3919fe068106bb01ab4f4041a291a2e8cff0341835d80d5c7a0218bc325a105c10021ebe88bf0f37233fc0d5804004f4021af91a1c0686046f840882e223ffd2c2c057142b4117a868fa1a4919fe068506bb03578f3a479847ffc3ffd2c2c0ac602b8a15a4803479642a1c237c803415090a868519051b014741ede9e591ebf0686496e9616829e17c382cc01684f2dc22bd115c887f022410068241a6e047ffc78e531a61f4609a4053c3587047c49330d5e867f24f5823e41005113c04144367236991b3c0da7036a81ba00e2a086e34b305240a87040142e2a1574157c0abf039e01d700fa807d5040b82078173e1e3842cc02c3cdb5c150d0a4878d6161c3ffe3c360bff0f1521945161e1e14466381998193e8b8749458e478328a3ffd15ce0b0f09ba878510cbc8c1f49e9072687ffa16b8126c8ac602b1011784c342ffc0ca29e120f0a82c3c26ea4f220c1c0b0f0a208622824221945113c1de90efa22478161e104d436881b580dd40e3f0723821b8193e8c9e4339077f90c1c13720c450651432f21c991b3c070e05c3a16c0efb411b447b431b909881386161e04844ef6824bd0dc290e446cf14288242212a8217a9234255b0543429a014d409088b0f02dc84390497c150d154e055602ac0257c09621dd1439f01d701f0e07d50eea02ffc161e74321ffe85a102b087d28241a19411ffe9d9d42d302d380b52074203b001e281f1c0fa603f401fb02fba8dc643688389c3b7885a102b08fbf87ffa76e00f3a8b0e3b631db445fb0743116fc75820b8a8baf42fe9d9782a1217110b8a8fff44ff81104115e868a468b233fc0d020d7606b302bbd0c10060a02e6a1794175e85fd3b210b0f3a99040147ffa2b9c0b1c95630b1b05c54beea37190da20e2705d7a1834ec7c5f750ca286e14372236781b4e0e37039101ca4187e8c9f464f219c418be197a0c32197a0802889e036a81bb810dc84182853040047ffa2b180ac404084cd981120457436bc1bbc759e080289a60e8104fa87ffa2cd831a675a21ffe856002b0816343f042b18cd9c10051ffe8ae7044f013c113bc8837088705c54370a1b890dc88d9e06cf8369c1c6e0722039601ca4193c9d5205ef0c3f8328a18780c1c065e431f067584d384fd87ffa2c3838a474060b8a889e036b01ba81c8e086e0270217c464f4741c2a1417150ca29d250e9785d8c0c42862245d7a18380e248e2746cf01b440e440e4f064f219c432f417151c6e871c46cf0367c0e240dde05d7a13b9178c13c20ca29d16471ba1c710e3a8d9e06cf81b440e4c0dde0723813c1193c860e031f065e82e2a19450c428622430b02f780c1c0c9e4ddf865e8dd017dd8beea1b851b3c0e3703911ba6851f03ffd0882140c4ba09782821284e08242215090b8a865147ffa2b9c0af01c630bb08732d17ec0c2e0e2a238dd0e3a8d9e036881b840de00701038201b580dd40e47064f217c40be006410e6782b980b0484460e6aa14b00f7089f6059b028d808e007a5423e227f80d2290ae115d0401444f05f750814040d043704e08200a12110878043e0b050bff3991086f0397144e8242215090b8a865147ffa2b9c38ee8526029601ce41cec075803ad01e101f0c0f9607cf0196038f206214311218680c1007a544ff072591b3c06e8037701c640e440c9f42f082ebd183e871546d3836981ffe8b360e4ca20f8284408af42b082b180ac466ce0802841449fe9a5282e2a3ffd1c1c071205d7a5d8c0bc405e103cd2327d08820e464457a367c0d148d164384833fc0d020d5f06b3015c815de856102d601f150b80858d45b7058a87ffa6ef4e18c17150ca28fff4573871911c6e871c438ea6ef41b3c0d9f036881c480e4c070d072382ebd193e8c5f28611bce0ca305c543872387d0e208d9e036881b480e240e47038f07150175e85fd064fa178431142fd8185c18861ffe85a1059f816f8389885610fc105c54e19a17f417ec0baf47132389d1b3e06d106ff81c140e0404014242270d03872843c021f010308dcc3ffd15ce0ae60dffa1868e18470c47ffc3ffd385885610f8b040142c1a1601085415ba08028fff45738227837d41bee0e0ba38dd1b3c06d90370837f80e0207040beea2b98081a1bec42b7011390c341602080285c54328a22780c428622430d0186037fe0baf4a0d82f180cbc87264394a36781b4e06d5037401b902fba840a0206821b8270c10051ffe8ae7044f038991c4e8d9f036881b681bfe070506e301c082fba8ae60206811388dcc3ffd0ac239fe1bfc0704237304014242230b80c428e37438ea36780da206e1038081c100dac06ea0ded210f0087c160e080285c547ffa2b9c113c17dd457301028081a05804437017c8270418893790941b466381c49377c327e0b8a86514310a18890c30143842f081979193e872646cf072282e2a38dd0e3a8d9e036881c481c8e0baf43190c9f8310a18890bc20bde175f14b30a1d054247ffa161836e68549054b86e6908dc08df352b06514310a327d193c86712a190d9f0deb05c546e326e310da205fd05fb13d18241a15090a8c0549054b811f11a3e8690467f81a041a4e0699034c06c60d1d41b851b8c86e446cf01b441b4e0e37071381ca40c429b700c4508af4457211000894123a2fba86e146e321b911b3c06d106d3838dc1c4e07292ac51a4d0bce8693cd17417150ca2861906178505c32f415090a8687fe0d0f227f813fe050002a701524152e1b2403bd21cc01d3e0774077703b981dee077c476f23b7d0a480bff36a305ad023109368299055c87ffa2b9c0c3419740d38818851c6e871c438f236781b3e06d2036701b840e020712071701c980e540df7057306ce50b72044d0b07040142422150d0b8a86514497a14d00ab88a7f0a9c019790c1c0668462f8325c175e89a704dfa2f99098a056d08290fff4d8ea3cb90b4205610f1104c5026909bf87ffa6c690ac267f235fa18d3362d044a05b384a4820023ffd161c0867023e2347d0d248cff0342833f80d680d6e06af01b04360a8ad60563040882e221ff80ae285da02fd22e3c179c0588164f054342e221ff81ffe846e02380237c35561aad0d400219c35709ae342d081e711e9e8fc743dd21f480fca07e40292013480a781ac30d6987b182a1a17110ffc0fff47fba1ff41f7c07fc07af23d1d0f8084d2029e0148035860f6e422f011f51a3e8690467f81a040d4c0698035401b14141e09364286228590b5c05dc0c5d05434299013100ab886f946fb236780da207120375055784dfc10010906848e4693a1a5519fe0683068f81a0808fa882e08110f9f42d087c482a1a1ff8352a852603e101f181f2e87ce07cfa1e910f328f6f429082ffc09a4053c0d3881868137e86214a2da2758943c100109069a880204210c008c0047d468fa1a4119fe0681069381a60d1d4120d19fc8682467f81a0c1a5e069534750564081104004241a3ffd10fe0440202d065e430704f082a1217110ffc053a027b2129113ce85b434a906e84375236780da20712039301c74ab1410050b8a861a0310a38dd0e3a8d9e036881b380e2406ea027021385134e09a605d7a132020a4171509c084e144d3813185d7c17a430a41051098a138608009402090704004d1c8fff8241a15091ffe887f0230022bd0d148d16468ba33fc0d020683069381a600d2208f7423ea11b80a901916091d0440045f022bd0d148d17467f81a0c19fc069102042237c47bc120d0a84848e4cbb011b816ce08ae43452639919fe0545034c84a482002120d08dc083f269307fe07ffa2c38342e0ff742d0815847e3c3ffd341a8f9f42d0815843e241ff81ffc0d560366819e0988415091ffe996b0cb6212b80ac20ac602b1067f033fe85a1073f81f480fc0670a1fbe074e07df19fa876ba16843aec17110b8a865147ffa2b9c338407d003b601ff41e5c07f803fe066cc115e88ae443f011000882044609fa85e501e8e8f5e42e6a18680bca19740cec05d400c408baf43070389d0da24bba0908854342e2a19451ffe8ae7071ba1c711b3c0d9f037081c040e24072606ef02b98175e85834306816e40b70195d28530fff42d081e200fc407c503af01f940fc819b30457a22b93342844009fa818687a7c10010b88868a468ba33fc0d060cfe035a035b81aec06ae0204216200b9a8ad6046f82c9d179c15c61ffe88af4457221f80882044603ce21005090885434328a3ffd15ce0bff0cba018851c6e871c46cf0367c0dc207010393036d80dca0dde05730160d0b7805b902dc024bd0cbc8536049fa183809e2841c0262046a868f81a2408f8846e112f04004bd71795838221c151b3c0d9f071b838981c9c558a255e449232d23ffe1ffe886703be216840ac26542090697380a8506e146e3236780da206e8071b8389ccacc24bd0a6c197a0c140986139f05c543ba04ad00c4286224270a1381178c0bdf175f077545a387e68200a171512de04b8137d05c54328a3ffd174e05d40300818140c0c0c0e0607819700cba0746074781d900ecc0f1f03e503ebc0fd20fef02e701744195e0659083f2421c1c6e871c438f236781b3e06d20367036dc0dc206f006f301bd80e08072006ef01c341bee17dd0bfb21660303a19014c8ba6344befc6448bf2c3ffd088005ad045f0936820022d1c0b4407f947e32217c08640408467f21a090d0c8cff0341834380d8c06ca035f18a682a12150d1ffe98460c6621544300418d70c6c81de5095c18f442d098d5824223ffd1f8c98ea424223ffd15ce091e0255016c82e1424bd093018e6058708af82002120d0d148d17467f81a0c19fc0d2703488123908f8847d423618d287ffa1688befc634431a63f1a0ff28b0e30c505611fff04600811054242d0816880ff28a3f0ef3048442a12150d1ffe8ae702ae262c90a9818bc03bca1474147e07b443fca29980b42629e0a84854347ffa2d1c0ff2851e058701ed130c48532308f048447ffa2b9c3122077945a3816880ff28fc645870629030f624be2c2c15532ab7048342a12150d1ffe84980533014d00f6887a043168110430c49741025602a7c2c2c048e464b24de8693c12110a84854347ffa11e4095c187907e3261fc125e84980533014d00f6887a04230811042fe211f609088fff4573824780b6405b90b85048347ffa1684167c07f9432182c3830a207be4c2d212800b721862443f811002f28048e4b0b0349d19fe06ac02c022b382b8c5d04115e9616068ba1a0c0d5c057142b512e78200a12110a86892f453301420145e8a2e442b08ef82422150d1ffe97fe0238024bd08f88498029a05fc508821e820a8489fe04ff815380a8c0a9707aba1e81306407794c1a027d9304e84ca0269016840f7c95360ff304014c1705438200a150d0b44182742a8813c113bc8837020a22698089827de0908854347ffa2b9c0ab884fc429a024bd0b6404a90b85054242a1a14640aa405540bfa06008301e89fe04ff83d5d0f4089f644db89de82a1a5fc90a8485434257060200a401efa090897fe0497a12602fe2047008f90fff443f0110409e01e8209068fff4250011c0161c047c468fa4c58348c2e1d2fc82e1a10ce10410ef30a470ef30483468fa1a4519fe068306938345c091c88a742230112409f83d5e10ce1de60b72048447ffa24bd0b6005611f8d05200a8704844bdc054382a1a1db909644aa60b8885cd44c382f5c26cc120d111c137802472349d19fe0d362f450542469f24de10d0604ac282b060d030702ebd0cbc86420ceb048442a1a14c82f6887224723a36780da206e106fb0157112be5d920da237da175e8c2f09fb0651464f2327d18fe06410a57149c8241a150919fc8682467f81a0c0d1406950247212b0089422ba0c3219d608008fff4210013650ac4261e08008d27434aa33fc0d06068a0341022b9089010220800848342a1235d90d7886be467f81a0c1a1c068a034a81a18091c840842560223845745e08bc0c1420517449102e2410010906854242e223ffd2e9684ac0ba9022b9111c094702508102119fc86804342233fc0d020685034f035bc0d6c04da4ba98173517ae0bd602b0816202cac12c4497c18340bfa188a0908865142d502d582e0410050908843d093c8e6e82a1a3ff80f5487bc430d014f027ec15887ffc3ffd0ac44f9e2ca806204311218680bfa3d7a090685c447ffa4de0091c84da4996213348bd4171124885cda0906854246bb21af119fe0683034501a54115e84ac0256848e82a125cc9095804ad2e5d08af4345233fc1aec5c920800848349bc0123909b48d274996233fc0840068a08ab05c44457a50300d148d16468ba33fc0d020683067f034dc1a7c09b6484a84c49261205c6130f040042a123ff81ffe96c0442f810c808108cfe434021a0919fe06810341835180d6406b8034d01a740d4a0d87034a81a840d6005720b77047982c2e89c6030405bbd088204e94577a297c0a60561a2cb017160906854242e2219410ffc0fff4b6d2110008820452044f8123909c4053a04f3a13d90bd206144268a19b896e4150d2abc05062d9505c4432823ffd2aa6156e0577a15880ae005cd4325232590c7006610cab0fff4310a18890c300c2e0304050e4a96c15090958044908ad054347ffa5ad50a0c155e0310a1860185c152d4a63015843f2415091ffe96634b19a16b02d4484ad0220022bd0d148d16467f81a041abe0d6602b902bbd0c1011e62c2f04004241a17111ffe968a0563015882d1a868a467f833f81a1e0d2706bb01021091c85cd444782b5c133c0471084913f508ab0bf602fe8baf82002120d0a8485c447ffa21fc08821671467f81a282710157849fa81239151c0694434aa1a590d020683034281a940d0406bc035115ce82002120d0a848cfe069381a640d4006a406c301021091c888f0256014e8ac2c17152cbc3ffe0b8a8fff4b09847982c2e86080b190593d0882165405d7a30b82abc18860b8a85de0306818850c341e620906854247ffa590519fe068a0359022bd0958048e434b21a140d6205722c6b048342a123ffd1a4e0d5f0247215c8095808af468b21a041acc0aef42d6055985c3c15090b8885c5432823ffd095a04400457a1a291a2c8cff03408357c1aec06c906b3015c815de85ac02d7015880caa85cd4334817942a5a85de175f155e0c4505c442fa02fb82e6c150d0a0c57ae0aa0956e053b051ac577c120d0a8485c447ffa57c0091c84ac022484e210a74068a468b21a3119fe0681034281a901aec06c9035c8355c2aa605504ac5a27380c1409e7427b217a42e6c3ffd1a4e8cff03450575422ac120d0a848fff4ae5212b0095a0a8e02472349d0d288695434b233fc0d020683034281a280d4a0682035e01a882ba88ac627eb040042e223ffd08aa887f02208102109c409e744cf117a8200217111ffe95a84220022bd0d148d16468ba1a3119fe0681034181a1419fc0d5f06bb01b241acc06ae06ab815c82aa6156e0577a1820158c05620311210210b9a8be7056b816682b8c120d0a8495784345234590d188cff034081a141a4e0699035001a901b0c06c9035c8355c091c95530224814e80aa095850ac5a18200c408610027b22738271419411ffc0fff48c3a19880ac22d7a0800865043ff03ffd0882142242710279d09ec899e0211018510cdc12921ffe88ae497413f58307065e8328a2e1d170c95300332016e49cf4120d0a84865047ffa16b809340655453b05508387236780e4c558a083a159a0a8686514283050b50b8a85fe05fb8baf82e221941192c864a462b818a80b9a86380cab05424a2b865082a1a17150a06061a031021885282885de02f68baf82a123ffd08800a5e02d68231849b45465193e8e464723a367c0da20e1f05c3216e00b72048449d386518238018f008f8851449bc8d1f833a865e85c3a2e190b70531a0908854342e2a194528360baf432f24da40e528b8746d38257c096206e4125f0400434101af0081094a524f710d60d2105434328a53ec29da95034a8604aa5170e8aaf0387218891b3c0cc72855048442a1a19450ab4095f025881889125e8cc72705048442a1a53a50a868e1f43688391c0a48327e0a86861802dc018850b808aaf0282838791c3e8d9f036881c681c8e14a4193f048442a1a535c29c40b8742ac0257c09620c9f4497a41e43914150d0ca2870e470fa36780da20726072381979193e8aaf2837054342e2a19452996855a05c3a1c391b3c0726032f2331c18be4e2a0b8a862143112506c0bc250e216be05434328a4e1d0cbc895f02dc93c782422150d0ca2852a052b81ec10fa087c545230319c0a1c8c9f437aa367c7234367c384c24bd0b72255a0b8a87264727a36780da2072207138327d18cc2ebe212e17120b8a865147ffa2b9c0cac0618061f2178460fc18c432f4500c2e6c150d0ffc067e033e8ff787238c9f8200217110ca08fff4457a1a291a2c8d17467f81a040d060cfe0352035d81a8e0d3e0a3e2223c081084bc026c2265c13cc04e8430114648a39a15090b88865043010180c0c0804f642a204e982e2251bd132e05da0b9b05c4426c22ed80bec1736182c19560b888fff44cb826bc0b9a860a09d5060a0b9b0400421882178204412111ffe8ae7044f01278221c188513ec8e3746cf06f08677137f82422150d0ab0095f025884491125e90790dd104844a23054382e2a19450c380c372869060e030694388713a4bd90da2095f0258937d82422150d1c6e937246cf0257c096206e1125f05ac15df05c54328a1860185c065e45d7a393d0da2389e0cbc85b202dc05c08310a506c0c30197a0e4c197a098c13c60ca2870e071b82e1d0ccc188a24f422be08008fff443f811009fd4150d0ffc05061d9f05c54310a1889185c060c175f069208f90d17115d0fff457382e190e1c8d9e038081c1015cc16021ffe84410457a345d0d060d3e04db212f409784f9e27c61a2a19fc0d270204222382474499c68fc10050832041809dd0408467f233fc0d1408ae42002120d2710088f202d065147ffa2b9c0e020704039302b98214a16020bbc13c60bbc307a0b88868a499a8173519fe35da11be11f219fc0d270832a2238808419450e248e2746cf01b440e1c0e4f27930cff1a3f06d11c9f0542451f04d886cf071987138baf8328a38dd0e3c8d9e036901c980e2011140cbd065e45c3241e03934100108028483424221051125e8415024c1016880a048e82a1211240a74110927110542428e025dc26c434f926f08683068b938882422194527448d9e038702e1d170c85b809d2a367c0dc40e4e203b089e036d01c149cfc22780db2070402270582824223ffd15ce092f4370a36780e18070e02d90b8783870b87824221b390da08d9e036881b740e1c0dc602412405c5c3c2ebd185c30fa26f8150a0908865142d802d7c125e865e43722369c394c33bc32ac11a020a43718497c12b0089222ba19fe1b1a19fe1aa60d3c92d72677053509e105b8030c04d582c0412110ca28e37438f236780da406e1039301c40810c19450e1c871046cf01b480e4c071e032f2183031143ffd15ce05b9022682e190e1c8d9e038081c1015cc160e0ca2870449a2870582002120d0a848fff4201021fc08aa88af4256012b4112e848e4344a1a0434a436781b3e070e071b83938170e8b864310216e00ccc197a090685424247212b498d44b6034541b4438ec10010d148d17467f81a0c19fc0d3e02042133426d43ffd1a4e8694481f233fc0d02087f034501a24112e1156081090064340233fc0d02068a03448225c4574120d1ffe869e469f233fc0d060d27068b92d182e2217742e6c120d0a84865045270293c2a841c711b3e377a105e1002216a1c4a1c6e8d9e0e2505434281814143cc4150d0ca28fff4573819e819ee065e4393236780ddc0719060f04f182a1a19451c4e90404368819e819ee0e4f0cbd0702072782b980cbc85b80b070408443f88af8200217111ffe8571456b02b180ac4040842e6a1a191a1c1afa08e4129209088dc60967892f8247233fc693c1100457c33fc0d5815c60b228c760b9b08af4220048e82422150d1bec0e1f02ae224f85c3c12110a868651432f21c991c9e872946cf01b441b4e06dd037c81c381c4e06e402ae22e1d127c092f44a7812040b8a8bf702ff02ebd10ce1dd20e3a86d10dd51239486b862284eb89c7867f8cfe8200a17150ffc0ffe04138259812de04b8025c812e80e640e6703a883a980f0a0786078783c5c0f18078e43c801e441e4c8796040b010380ba005d20932849f494541b4470fc150d0a0c128424fd071e42ae21b486fbc194524de8d9e039310a584bf85cd830c89f689368b8688f3049b493c412f04db442b8348c18684fbc2e1d0b620484493682e190b72092f4370a36780daa06e824d30e1f436881b580dd4089e043709be867f8d6e8342869282a1a19451ffe8ae7044f02c3823ca86560928214d80b620b87470f2367c1b5e06e506ef043680888093f4467112e824221945248411e6088582e19170e85b90333024bd20f4188a1b3c38de0bec05f80b9b04844916248f51b3c06e122590fff438702e1d16be44ba0a86865146fb81c4021b015720a8686514667019980ab88b87437e2369c388c12110a868fff457382e190e1c8e1e470fa1c410e228d9e06cf81b440da40da70370837380dec0dfe038081c101c1c070a0390036d80dfc07090395036f80e3c06fc0497a2b980acc11e608fca1544129c04a8029e823fd17fe064402c1a16050c3a056e459721625162e058c0cd105434328a1571199e0a670332833380c4091e7047fa145812ac88d642c6a2ffc0b148644057f8b2f88dd84848283054382422150d1ffe8ae70895a44ed22fc05b805c321c391c3c8e1f4388236781b3e06d1036901b841b9c06f0037b037f80e02070403900395c1b6c06fe038481c681c7c0dbe038f024bd15cc05660250015000a0c0484487ca46e1094c047502b70581847fa14580902895643c1210b4088c0bff030c010010906854242a1a3ffd15ce06754310227d80c8a8608060fa3bfd09ca053204ff029bc0af00580446b218d40b2c058d42d60461d10fe0440024721a510d2a8696434081a0c0d0a06a5034101a88081084e2026709e787ffa11550d148d16467f81a041abe0d6602b90aef82422150d123c050622f305620b9b05434328a3ffd15ce089e08a621c391c3c8e1f438821c451b3c0d9f036881b481b4e06d906db81bd80e020704038d036f80e3c06fc05730454c22b2055c4673829fc089c160e0a868fff4573814d0183e06180c41048442a1a19450ce810b302ae2127047fc12110a86865145c322e1d0ce8049d049f015710df28df646cf01b441b6e06f606df042cc47fc19451ffe865e439321ca51b3c0da7038701b90170c8b874896a16c00ac21e26090885b9125f06514891019790e4c8d9e0374112484a7901782a1a14184dfc150d22269114438821c450da40da7038f01bf00a0c05434328a188521e443ea0b702e1a09088543488582e190b7411064497a14148724150d0a0c43d60d1489ee467f86a48242219451ffe8ae702dd03398125e86e146cf01c641c6e0c1f187d0ce70ab90484448f042f421a22e1a1c3e86d1037509bf82422150d1ffe8ae7049f014d0170e8e1e43882367c0da4071a038f0307c311419450dc286e446cf0369c0e1c0e37039482e19208418860a86850521690ccf170f06d20e3d06810d510cff035001a9009c4279e0ca28fff4573822780e1c8e1e438821c451b3c0d9f03690369c0e4c0daf06ef01c680e3c06fc032f2110c856c12110a86865142dd012a80cbc855c43932367837cc18384ef419450ce80b6f0339028b823c41a0c68bc150d0ca28fff45738157109dc0ce7060f862082dc065e8241a12110a848dc6070f824bd170c849805b3012390a741292125e86d11b8d05f505f785cd84db21369080085c4425f025f8081084cd0b9b05434328a37d81c9e055c4667865e82e2a1c390e208d9e036901c480e3c107e175f097e0b9b05c54328a18140c0c18821c6e8d9e0dc30d9e0e1d048442a1a19450a540a560ab9061a0f5d048442a1a19451b8c0df60727824bd0cbc8534053f855c8200a1b4082cc10010ffc079203ed0408882f241350da21b42080285434283041350da20dbe037504151086a043608290401424121205202484e0420e0215820a412110ca28dc6070f81c741c9e092f45c322e1d0c4285b10673065e852385438242240b0328c10011a4e8695467f81a0c0d3c068204db2136912ce1022090885c54328a14980f8c07ca03e702ebd0e2490261c4f04844328a1b390da08d9e036881c381b8c0e4f05c322e1d0b7005b9032f216c4497c10011ffc078d03eb0408824e892f8247210210d2a86830d050543452384e18241a1ff81f2e0fd6091d0543433f01885170e871e4369071082002120d19fc0d27020421f041f4c123a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15285 19380 == neg 8 ||| neg 34 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 34 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15285 19380 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 34 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| neg 103)) (b8 : f 8 = true) (b34 : f 34 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b84 : f 84 = true) (b100 : f 100 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 69, 73, 87, 169, 200, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 34 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 69/2=34 by decide, show 69%2=1 by decide] at ek; simp [b34] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b34 : CertH5.Sinz.extAssign p w 34 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (34 : Nat) = CertH5.slot 33 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (33, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 33 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b34 b36 b43 b84 b100 b103
