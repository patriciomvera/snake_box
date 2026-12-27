import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 4496351235) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 96217938911367))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 18143082815497)) (.fork (leaf 26939175837705) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 6107144219))) (.fork (leaf 2080595979) (.fork (leaf 6107160603) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130303739125925))) (.fork (leaf 130304812884139) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 131404458746027))) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 132504104607919) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 31339638464533)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 1499191))) (.fork (leaf 31339772698647) (.fork (leaf 65424767508503) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 138001394393243)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585))) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127007083520135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57730333745221))) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 59929625501773) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 44535523155985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 132506252353737)) (.fork (leaf 140243660158007591654981776) (.fork (leaf 140244250453817950360633488) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 48933972254741))))) (.fork (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364353055)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123710025179297))) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033)))))) (.fork (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309313731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807751488355205487820840)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 149916247450678124873580752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440164409) (leaf 66528306077785))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305946681) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 70926889607261)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 70927023824991))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4309327) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4325761) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4407719))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4489661) (leaf 4407743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4506059)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4473317))) (.fork (leaf 4407783) (.fork (leaf 4424173) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 1531915) (leaf 1138747)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12550848566))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14228611156)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116562057658446))) (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 37984780302) (.fork (leaf 38521847846) (leaf 38656098346))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38790381618) (leaf 38924746820)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434)))) (.fork (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592))) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061))))) (.fork (.fork (.fork (leaf 42149421623) (.fork (leaf 5145195) (leaf 5227125))) (.fork (leaf 5309055) (.fork (leaf 5390985) (leaf 5472915)))) (.fork (.fork (leaf 44968337983) (.fork (leaf 45639508545) (leaf 45773742657))) (.fork (leaf 46444913219) (.fork (leaf 46579147331) (leaf 5702213)))))) (.fork (.fork (.fork (.fork (leaf 5751477) (leaf 5767863)) (.fork (leaf 5784249) (.fork (leaf 5833407) (leaf 5849793)))) (.fork (.fork (leaf 48189956681) (.fork (leaf 5915337) (leaf 5931723))) (.fork (leaf 48995361355) (.fork (leaf 49263829579) (leaf 5939787))))) (.fork (.fork (.fork (leaf 49800766029) (.fork (leaf 6095583) (leaf 6161127))) (.fork (leaf 6177513) (.fork (leaf 51277341265) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6267475) (leaf 6349397))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xb5b284da097ca28bdb9645cc8424816b65136c09b7026e014880a340a3a051f07415080088d6428c231c8bbc0880b02030219c086804710239037ac1be40dfe0381038580e1c0e1e07130389c08080df6437e37378bbc20e2b6ef601c11172777961ffe8560042b82b98b57c85bc02df237d82b094478a2385bc99bc94af70a310f8e039517670bbb68eaebb915dd8475981f2aee141461979088572ee422bdc1c2e0f2607a301dc11d9c8f5e43e837378172404fc05792a338755177091d3e0eb30747b2be83af43e28979088572de2079540f4005186ed4976d01dae0eea476da2bc809f92a7611ae85184304b76a113fe0502047583c6d1e6c8762427e2db3a57f87d1ad67976900ec8dac71dad05185713b737809f80f6a42b09379115be5ae21ffedd90437b037cc1bfe0e06070b8387cb7888560042b93e3c38341d501d540edf6d3703e28baa0856105c98394c0f2007c2079f810051656dd572e6d3594118e68c76431e218e818ee0c7a064b019480ca80c9f2eb82297814be078c07a3cd1bad399756111ac88d7428c2182513fe0502047581d895b668528027d027c80eec8eff6e6c83c7d9e8405944593a16040b104a982ab75aad9e4f0aeb03d0169cc0f22511e288e169d43b341e800f5c885705731740c0f205cfa43e101e4408008b2a6e82a296814b6052e03d103d2c1ea6080704050166016660ec665fb22a3d4fa2063a066ba33690c9c0cae066381a3018ee063e04af019580cc40c9a068b01288119e88ce445b9743059588b770a3f218110db48db646dba1b710d280d2b0697034bc0d680d760360835e81aa406ba2e6b09ebc1ddc878044e32c5a846b2146109f409f2077721e01089c98260f884f8f0f6d0400446b22038111e0448046f811c01cbc0e67b55f08d6428c218210f205cda42be015f80f420f9307cd8236c11bc0ece6e728b94513e40f6e47852aac8499288bb119d0b7707b72932537c8853c063d0339da7dc14610a502e2261641557879fcf9882b90584908a3732611ae8518427d06e209d6684a40284013841454220a4274211f117552bba1174119a145e851847ff03a1c0e820e6f073b838b81bdc0e8b0743239e818e45a6c44db026dc09b80522028d028e8147c5c17b8cf08c7025b028bd0a308ffe2e501722d1bd6072e463916c2d136c09b702910146814740a3e2e0bdc518517a146116568ffe059f816801c4e0faa463916c2d13ee09b604db814880a340a3a051f01dd1b82e5c6a0f2aa592828c3722118e47416145e85186e3da26d8136e5c7e424a170e4b8f28710b8a90ffe070d0386ee3d56c2ce82c7415145e8518424a16c2d136e0522028d028e8147c5c172e3505038a3f88abe0755590f87ffa15040ac1716a0a308e2f03a301d100e700e7b06f783a391ce48e73427e02e485c44b31a0a3084942e28971210e200e2a06fba37e974576e720802840e040f01cc41cd60e6e471ba38e91725638a0a308b2b4304b70f9167e05a002f302f380fb8d9b8b3e9051844fb83aa88f900f8a90390400446b214611ffe880b02030219c0868047206f5837c81bfc0702070b01c381c3c0e260713823681bdc8df6437e21250b1c489f705c9894ad0e088d2e02b0170648e0ef7da15be22baa1730754079f81f08b8240790b7e50b2a430423ffd0b940b9602e60387c1cbc073003ad03ca81e9c0f9607d701dc91da48e87492a96fbcb1c4dac345c982b7c15dc07b1685ca3dfd437c84420299031cd3c4a2aba1dbedbef0729dbdc828c23ffd157c0abf02b003e281d5450f96de2039f9092809f72de0165cca24e33fe28a703d7c0f3944eab76e5bc42de4038bc0e8c0744039c039ec0e84073c073921cf90ac20b93288f06df8a23815572d2322baed3ac1461092809f72de05bbb8200a235d1034081b9a290401420701cc41cd650bb8f7f39b228fe23aa82a9f643e0a820766446ba1461b7488528024a01248124e0e2f03a301d100e700e7b03a101cf01bde047c61644b4cadc416e301f1c0f8a03a02146113ee5b994200a235d10356c661d545a416dcaa1e32c6e5638928fc86da46dd21a501a6406a4034c0d03526642b7c1f1c0f8a075550b98213010a0437c842a0639a31d90c788c7e431d031dc18f40c7f032201a201a3e0ce6068d819f8b6c20f8a2db836c481d1614c4b2e90401446bb68c4b6c85a42440d810d810dc086f047b023dc74576c4e1c540e6b28fe074687c703aa80a30db20071781d101cf60742039e037bc1cfc8e8b0a62165d043dc0e7f6da5229280a4c04fa04f901ce98eb039da0a30860856562886128fc85de05df034b80db48db6436e235ac1ade0d8606ef037980d280d2b069781ab81a8e0d7a035d15bfc96a8073a473b2e96515145b284292085b10bf0220d8965060851052186816140c1f462522fbc0bd01806080288d7428c227dcb6240f8a2d20a206c086c086e0437823d811ee5012975f0b2a430422b7cb61885e405e506028a62225f846b214610c1087fe07ffa46e8b5ba8af702be02bec0afc070a070b839580e580eab075703c980f420f9303e501f3811b608de030601d0509285ac3456f9427d0af439d7429901f410ac0509d4214010a8200c863a066f819d81a0e05564555b6b70dcac1e42d6943ffd0a680bd615a512f94e82a146118e407c203c8046e80f8807c6079fdac187abb6b2c1cf4857ab58d04b625e42215c1e6e8561b5810518473d21250a3f88abe8eb50754b57f0af2a53b0708b5610b2a5169232290c8c9ba2031d031e819a6068c033601a2828e605494def8c078729daa9842b82b9a889c14610a5015574dbf59378517b69b1118e049007c703ffdb5425a6db1b10adf075504be51f145a892d4581e80b51e5a8e07b5239b80e2c0f3603e88795d0ac215574dbf5375842bd3e58af8a215c360c5b1e1ffe85602be3070903d001ca8b4dc58a707c3082a1159607ae42b082e4ca6ea8791288f144701ffeda7503b3210e8b1c1419e0802d9701657051863fda3b3d0a504ccc412d0fff455f87b6acb084be5b3785a38475503ffd1f1c5a61455f815800e0d69761f1407092d2e0393ec71c54eac9cc10050a30da4503a02125013ee590f440f01c991c74b40d685d810c80d488d4b435321a501a5c0d2f036d037280d948e0e9bc943e60a8246b7421301d010a30849404fb81ca88ffa8f4703b8a940523be88621ffeda052d14a2af8157e5a3107bbda30837d5960828c239f9092807bc44fd121f80e0cf842096c1e552d0503e281d544bc86ca581098b43a0e2f039e037beca44100511ae85184595a125013ee487e24272206c11ec081606fd238290e2c85611941a2cdc12cc595b12fd05184595a16800e8c89f78ff305184595a18251ffe854102b0012d8b3e68b3f02d001798179c0e2a073581d190fb8849404fbbdb087c503aa89790842610df231cd0c78863a063d03228193e158f028c367581c5e0e7b03a101cf01bde0e8e4739a13f01724529d510c234b81aa4155721d24ae48200a1461092809f72cdf167311036071645c910e92401c100511ae8440240e2207811e608170477038e9681a8e6e435222e489eb099ce0e180e5ab2110adf025b03e28b36d1f260e8c857a0fb90fff5cd921580750614c42cd5a3e380a30d994424a03aaacd443ffda0d48532a02f0a2f50df231cd0c78863a063d032280d100c9f068d8563c28e659744278813d009ec0edf43d00a6cc87481d9a145e8fff471781ce01cf60742039e037bc1ce6d8e953e8886f908540c73431e218e818f40cab032e01a20196c0d1b0260851ccb2e884f1028e0a99009ec0e72421d05618e0dc87ba80bc38a80e8cb04c0f69209146970357c0d8c06c806c9836dca1d804be425902598103e854002d1214e02a64267ecaf41c68a3f81ce2096c12f94384d94f8595a1ab91abe86b1434a034b81a6406da06e5036580b4491810bc50eaa07c703e28b21b64fa0a30874244fb9e3f828c365041ed4879c039f213f009291bca0ac251272881d29e87ffae6c8b2708abe055f9430e7ddd64683a042cadb252955746a7a354966088694069701ab81b8e069602f124cdc16e425fa08028fff454f944807bf28d2e034b0357c0d8c0d93099b82a691536897f499f15598200a235d0a3084942c87a2078112c08970393210c80ac34e26426c0f5f909d0fff42a0815807506072ab20d07d142bd481cac74a86f908500c73463b218f10c740c77063d033580d100caf032f0327c196c0d1b0ac7963bc0a30c7c903a0227dc09292072298858ec6c755394873f3637d15bf45269764c6b71d2885310750050172c6f8e7e828c212da8344875eb2841461092848b1a3f90f470725039ed8eb4f84a145e88c702481524d0bfc04f80384874150a30d8cd463912f987c703e2811ae860943ff162a115fc0aff072d03abc1e8e0f9a47cf01850b14e0f5f42b0816451b5c86d846d921a501a5c0d2f069381b680dc20d9306e5840900a308b2b426f13551266e238329bb05e2ac5312f985735374846ba1825af5a89ff0280014040a040722074f01e301e6408eb0477830a82374582944cf94da01e36856107e323fbc1fd60f1e47f395e8c0fe214732bd2812d81726060847ffa2a7c0880583a46452322d0c8c8c8e431d031dc18f4063e0639832b80cb40cbe0663819c80d220ca6065d01930199e5650026093e9c1f7e8f1f67a1161245b660762421d11e0042080c1f6b7003bfd137e04b103f023ef91fbc0fdb03f603f580fd40fd307e9161341f74a21843f3234b81f9e069e043d0fbb899ba21781a548d2b26cd08d64517a14610a5009f2027d02c9d0b288eff43bb216200b024a9804732287a5a5c14615e6e884e2b28231cd18ec863a063b819980ca8582b44f9013e81dfec7760eed2db321d207628517a3b5daf5804b62c038222d10ae084e2b2823c6d18ec863c42b082e4c18ee0c7a065781978196c0f1e61d2022290ec484c0021c058190a20434944d3359340bac077642f1248f636ec146108800c8a4645a1919191c863a063b831e80c7c0c730653832b80cb40cbb065f0334c0ce4067c034601a440c900ca6032b032e80cc40cd2033801a400c98066c03410333caca0147327d294f791e36d2db02b082e4c0ec484c007e32ba1d5cec0fbf425403bfd137e09f203f031ea81f968ffb03fe03fdc0ff40ff207f703fa81fcc07f003f703f681fae0fd603f503f4caf70133707dd343250fcc8d2e07e721a800fd0087f0fbd0b2b4693a34a90d280d2b06e3835e80dc405e2427822dbc5dd41caabce41939193e863a063d032280c7856501117064e6bd08c9f83462346d0c740c7a0645018f0aca0bcde1654860843ff046e8ad8a899f2b762109810ae0856042902138aca08c73463b218f118fc863a063b831e818fe0c8a032e019980cd00cdf033b01a040d100d1f032a01a48196c066e068d819f80982576d42f202f281d740b2f059903d9d0b840c0642b956db8200a2cad28e65763452f0297c2a94079c668d10e90763c3aa80a30d7232bae214a02aae90eb44310518430423ffdae90153a2783a15381eb4843a10820e4009e4cccd157bc2307d09f4053645f703bc90ae4ea320a30d72e42b086df8377e4f264593a1651ad8c84fa02c0834b81b260db7054da8e0d0a620dc7434a0376c95e843a4276883b2d0ec08572addd05186b93b0e900ec8aa85427d15be43bc414610f0489f21542d45385c9847dd0db48db646dba1b710d280d2b0697034bc0d5c06b40360836b81a8e0d6e06bd035481acc0dde035d0555c1eb4d6f842ef02ef8ae0807824911012c496a8bde60a30d6f903bc213e8a8a68518425213acd0a10097a426a099aa3baa1d7828c2969d164e859444f9013e80b10058103c124a9c3bc411440bd82b5a438c3a5103e313e94a7bc8eaa179ba191918f4064c27d395b6c3d7428bd5ebe8a1f04df2281d82941584172607a00595a6df8377e511e26542555c164ed6c646970357c1b260db7266da2a69153684b2053f8cc1c25f43729efa41001145e8b2a430423ffdacf4ba83042b82b9874a25371425b0179017940bcb059782cc8182c0ee74445a322919168646431d031dc18f40c730327032b80cb40cc7032b032e80c98068a27d38233d119c8602451b814781eecd683421d15a3d0804053c022e0a6d144108a8f422701544128c1322080088d647ffa203d14ce089b25e4a6e7111cc855a045d0257c96ac100111ac84c01757a6fbc101e895f444d95204473414610f8c56274294012d813e404fa2b17b59c10f4158d6145e878243bc21438ac9a565010e314f795e6ec6be2158140c8747a0c8a4645a32390c740c77031f019380cb40cd3034601a44194c0656065d033480d200ccf296d8130173b4100110a4084e101f08d64517a182118e68c76431e218e818ee0c7a0333019500cbc0c9f065b0346c60a4850405050281c11cc8c1f4260022e8291c269a0ac20b93075514480a75885721ef50e93076da3b680ac20b93289003b790ae54eb208008a2f47ffb5280aa0085610a9d21d481db6d30f42b903d6d096c55c945bb82ef828fc86da46dba1a501a5c06b40360836b81aa40d6606ef0555c130c55f8442902138101e8c73431e2875d0c740c7a021c010e82c0c8666068d81d910a201473250684ce8517a14610c10a1c6179bb1af8856050321d1e83229191686464647218e818ee0c7a031f01938194e065a0669834380d18069106530195819740ccb066901a400d140ccf296d813000ec8ae87573b11edcaafa0a5744cd2286c09480a4744d321de114144e2a08028b2b6aa4955d8438c2f37635f10a34856050321d1e83229191686464647218e818ee0c7a031f01938194e0cae032d032f819a60d0e034601a440c900ca6032b032e819960cd20348019300d04068a066794b6c098007645743ab9d8095009bf03c131ea88f6e558c469701a581abe0db704bda252c129405a2440fa2d78106e257e0a30860946a9036180db00dca06ef155f414ae8a1b028a02699186685d605d505e0846ba1461140c0a161829211f150691c1208008a2f47ffa109810a4084e0407a31cd18ec863c463f2875d0c740c77063d031fc0874160643330347c195e065e064f832d81a36067e026001d910a2014731743b0d25148e84a804e98281812fc86ae46afa1a501a5c0d4f06bf836180db1251608008a2f428c22938124e1557458f8353d1aa686940697834e80d4206ae035a036281b3e06e606b382618aa4a842604290213812fc880f4254031d90c78a1d7463b831e82c0c865e065b01441d23c87185e6ec6be2158140c8747a0c8a4645a32390c740c77031f019380cb40cd3034601a44194c0656065d033480d200ccf296d813000ec8ae874c70a12a00ba80baa09a5ab498336c0bea04a50116856f54eb10ae40eaa02003535d084c085204270203d18e68c76431e231f90c740c77063d031fc19140666068f81978193e0cb6068d819f828e654da6a71a2e4c3d741ed9874804c01743a12a012fcd4b006afa34b9efcc3b6d1dbc8b93a5b521c629ef212d85e6ec6be2158140c819148c8b4647218e818ee063e03270196819a6068c0348832980cac0cba0669019c00d200ccf076fb4b6c09802e874254152c07bf28d2e034b0357c1b6e147e04bf24cdc3d742cad2aae8d4f46a921aa90d280d2e06990371c1b6e06f00a3f04d2d178c85e245abbb5c8200a2cad14bc0a5f0aa501e7117260a9746c92364d0d280d2e06a7d124828c21ff81ffc25a42a3d22f1c0e280e6a075d03cc80f540f9e07d783ecd0fa88fb7426f012daa3f428bd143c08ba13b74b34694ea215c0ac23d9e25f29d0547c701001a7ba53f1442b02148109c080f4639a31d90c788c7b463f218e818ee0c7a031f031fc19140666066f833bc195e065e0332019a819cc0d0f065b0346c0cc0067e29fda46e81f140eaa141ad452a1d207648200a2cada858542f2a22a297814be0e4a03c603d1c0f58bd521a261b3d828c30e90a7c854376a1da3b5d0ec48f1b42e4013f1728c1461a53a9e55027e47bf879b03ba91ed48e6e076b26df82aae1e559bc90401440d90e9278cc100511ae8a2f428c22ca90c108ffe07ffa267c43aec3a4021c058190980051021a4a1345134c89e7045d012b09b428bb2055b02cd90a7c0588060fa2fc80ba009db44df2f611186e0aab429a02b9ca758881b0437823d811ee071646fba13f017241bb50c56a2938593c54e81d5411ba07c503cec1c9e0f6f078f01c18a53a1ef28e1253e869f514fb01f154f7a0a3089bb1d950f8a075553ab891283e281d5404b697610ecf43b8a3d7d0fa2952242e44ccc8a9d53d79d418215c74a2470929e4848969eb41e4680ad4f34a7a20ea625d833fc1d234bcdd1d544bb067f834ae8517a3dcd5e6ed3ad9f350a2f4445ae8f419148c8b4647218e818ee063e0639832b80cb40cbb065f01a300cc40ccf069301300a7628f7369d812b7113d7245e1d554e6a145e89ee0a9511db84f734ae839553758517a87181116ba3d25e431c248d7c0c8a4647227b80c74063e0327019680d180ccf02604faf8517aea0c10ae12d125e4227b9d2143ffd7bbe46b75107210a0085421be421d031cd18ecd2880c790b2b4304a11a10d488d4b435321a501a5c0d2f036d01b840db00dca036504090164e85e2454d231780b702eeaa6de4be6145e84901d41828bd10af452e145ed2ac424803cfc0f6c87c629b30edf842b8ea0e781c1001145e860847ffb4c3ca6488426042b8215810a4084e0407a31cd18ec863c463da875d0c740c77063d018f8087416064333032bc0cbc06640687832d81a36066008dd0242c0a2004c0140182699869285d602ec02ec813ce4da1445d0307d0b1015f105f90276d137c8a0a075503e380a30d3262992a1e301e6c8762478da172009f805e2493e50c987a3b0c28f2acbdc8517a87188d7c2f375d1e91c2419148c8e431d018f80c9c065a03460333c0980531344f74faf88dd03e381f140eaa96dd04004517a2ca909f052d810e304b448d7c3a51179bb0a34856047b81d1e94878a0640c8a4645a1919191c863a063b831e80c7c064e0653832b80cb40cbe066981a300d22064806530195819740cd20348019300d04068a066782339a5b604c01743ab9d8107409bf04afb1ea816d6301e8f1a3ffe0a30d253165704004517a2ca90c108fff442b02148109c080f4639a31d90c788c7e50eba18e818ee0c7a063f810e82c0c8666066f81a20195e065e065b0346c0cfc051018292130028e609a661a4a176017644da15d2ca2cd9183e8ab605a502d1c187c2aae237407b6479f9459ca3f8074603a201ce01cf60742039e039cd1d16529a07472146109f80b9294310a2f47ffb49e90a823a830a6211add470a21be4214010a87faaa20e4639a31d90c78891e021d018e818ee0c7a0645032ac19940666067f032bc0cbc0cb6068d8130028e71c7a0a308b2b439f34864438c12d1235f10ac0747a5032290f02e4ca452088b689903229191686464647218e818ee0c7a031f01938194e065a0669833a80d18069106530195819740cd2067701a400d140ccf2923344810a50155746a7a35496608cddb434a034b8166e0a6f03570bb384bf428bd1ffe8e7f4563948ed09e20a33028e148f10874cc560981419611ac8b2a430423ffda070d1ae42d902cd9169449ca05eb02b490c04858205830307d11cc86288ec90a2f47ffa1238123c0a3b051f944801cfed05b682ca10ea34f428bd283e09ef08edaf7dd841428bd1ffe84262901af7cc283e136d4427827bc75160c73463b218f143ae9606431d031dc18f40873021d011040a211aa20a30d18a28fd22e4ca24085280ac69557828c21251f094100111ac8a2f47ffa1d180e880e7b03a101cf01ce6873e473fa2e4ca3b851d2467d233ed43a48c77063d021c810e6043a032f0327c196c50f844732130008384dbe145e84f1027b056340e7495571983234b81abe303a8edb04004595346a119148c8b4323232390c740c77063d018f818e6064e032d032ec19d4068c06530195819740cd20338033b80d20068a066782b1c28e6147b68d7210700b64103c459b27bb40822e15a1ffeae874260210e84c2e4762134f04004517a14611654860847ffa222987480872285eb43e1a1c4841c04f9013e81cec873a4287017b0a1e6c76a02fc02fbc28e60b36460fa174014141c555d058a478517a2ca90c10848e048f02918146c0a3b051f8563d08823e120327232790ca0a1d21f0381d180e880e7b03a101cf01ce6873e431d031dc0c7c0b93068f81978196e5120073fb416d8d3d43f6096c39b25d4194578a2c23e13a2730bc7075d03ebe85cc86f908500c73463b218f10c740c77063d033580d100caf032f032d81a3647c943e35149828c2125015dcf84a74a204f88eef14c40a399405d145e8fff4299087b9151c8a33027a01ed914ee0edf44af8e91d1074261e816c1d010af424dc439b03ec81d7c07dca13b0b93099ba349d0d2c869406970371c1aa40dde02f12555e891c146109280af37c211557660d060949b1a4cc288fc2bae7aac2ed8619c2e4c266e8d27434b21a610d280d2e06990371c1bbc0dba2db10a2f459523ffd092004f80465b4421192c8c9a464da299924dc28bd092004f8042b86e1c23341ff81ea4851847ff03d29a17439ee098009a64268a16d2821c38de86241001101e885a4639a18e832251da828e606024344218e80cb40cbb748f04014595a3ffd153e094b04a501689103e853a053f854c828c218251ffe8a9f1826039ec0e84073c0ac68555ca1928d2e06c30369c0db00dca06ef01789178c8baa0619a317818be0b2652ea8a5786af91db512fc894b04a52ece86fbd0bd846ba146111e4209f0717a1252456c1d91609839ca17261c9a18e4c1321e7e0400446b2e6c9a146880b021a01c381c4c0dee5169215e815dc0c8a4323238ad1c1c863a063d019f00cd814c475010754072981f10a13b405e0e828aee1ef708d64517a18211ffe8532283ca15f015f6057e07cd818300e82857a03e834235136f419a0ffc0fff68408ea0119ae8c770338033b80d080aab456922f585d341ff81ffe94c442df019f10c740cdf06839be583c8012d8976487c60517b41a90a420522051f140810cf8863a066b02a3d2b6292f274a221c6370309f796990fff421d3a1e8595218211ffeaeaf44d3216d017640b36460fa1740e2ac28bd148d40fe145e8b2a430422478146c0a3b0ac7a19390ca08651431d018f818fe0c8a068f832dc1a3c22d2426005819134cb01f05d902cd9183e8b4738ab158f4327219450c740c7f034403478a3dc32290c8c863a063d01a300d1451ee145e8a460a39abcdd28961a320a3089f725a6294ad171c05c40697043001aa40d8606d3836ac1bbc82f229883a5f466b233690c74063e03460345828f6074045770f7aa802a74150e1340464f9a9d2a1d54500e67f84ff5a8030e944438c0f76072793eed3a08cfa59e094fa49feb0f760e82a3dbc08028a2f67fa226d8136e04dc27d203aa89fea881b06fd237dd74572d320e553eee74a221c6079d81c267f6c28bd09f009ee9761072a075313edc9f7684b625d933e941eb4cfda4aaba353d2dc24ddb434a01db90a620dc70445a4b05785c28bd0a308fff67e113c350edc843a265433c99088c858104f9013e8191692dc478323bc918ee0a07259fa33483ee4089f0228853684cf8222d9eaa064647b5a31e80c993e9e0a308e7e424a0f7b1f08428bd0a3084f1250c01ef109f00e7e424a3ade85952476d5df4937605af84e15166c8b4a939505720ab11570857347778517a26d8136e04dc02910146814740a3e27cc03e381f140eaa97910401459522cad0c10cf0242e613c619f1e4d249efb04004595218211ffe8ae61658a17901794248f0301223390d10868a431d031e818e6064e03232454875513c640f220f8e07c513d951cb4077147afa15841726152246d721b611b64cdd566aa21a501a5c0d2f054b01b681b260dcb47070401446ba11009eae8409040b811d011dc0e37471d21c990ac20b9399df2f0e087d2835279c0edf8200b3d08164e859445850469c95e88ddb46ef337f50d280d2e05378364826c68696040fa4cdc14fe2a6a08028dae66eab35510d280a6f05370349c103e8a7f21814f2c45bb82e4c0b880b8e0a3f243001b6e8d2e06a9037782aaf3aca2dc24ca84aab816049e4acde40ecd2f3c3e3d0764671e8b9799ac60dc746e5b38b50d280d2f06ed836c895e82c9e9a28235e2aee8cdb4337218e818f40c8a067d83dd89e060fff523b4c2987bb13c0c28080f3b278201db91d4c0f5a4b70ce0a85c98f5a8a624ec88595218219da085ca05cb02e5c1c3e073003ad03ca81e9c0f9607d70305c1da4877247b933bad16ee0b9303d8a2b98984a8f6211ac851847ffab9450a5009f2078733b440f628ae6276c0abbd55d0ced34645a582808d8087205339bba829e022ec157488ce497886729577aa6fd574415866f2537390a624ea445bb82e4c9d8a0f7607ad22b989a604c250a9304004595218211ffece5842f202f281ece860145730299c0d10cc251247823390c740549441d927ea6878518828c2f7d9164e8594427d12bd00ef0ce2d42b9051990bd80604464da31fc68bc10051656ce97452f81e301e8e0f4f03d503d581db48ec7479dab3f26994100511aece8b440d023d811ee0710038a038a897fa8ae6165887068200a235d08804e774207023cc08f407310735039ac08120817023a023b81c6e8e3a4727ab3f00e4c856199df4e252714939c1178e07b445730b2c47bbd39319caece2b671d339a51f5e2cfc0f6505185728a13e89cb08b2a430423ffd0bc80bca05e582cbc1ece8efb45730299c0c04946d387d2cfc0f5d05184a0223dcc1eec43eb45730aa918efa09f20467222ec78343e289c8c8f9e07afa2b9859623dbe0a3087b66715b38e95ca28528271ea3cc859f83c6e2dc24ca8671c2e5e83b221da967e43ffd1b8e8dcb434a034bc1bb60db20593b2bd09c5a85320f5d0f5b43e02cfc87738b3f076dc3ae80ea48ae616588ea682b083e281d544dd50a911376c9bfa0f8e27053381914ec0a9766c50364d1a5c0dca05e3217899c200ebf43b116cc8595a18255c4a0baa02ea03b5ddaf41db91e3c0eca4d0f4de4a6fd83afd0ec41557265422c9d0b104af426f50ecb86edb37646ef41e441656955702ca22c9d0b104de426f503b7995e88ddb434a036481b8e1363454ba16e02f1410011ffe857205351315498b0203e0802851866a73312596988424042f012c81494b99e1a9e8d52434a034b81b2406969b9f0dae436c21a501a5c0d2706c984cdc54dd34ad14ec4d3d07c703e289b7688d74304a2bf815fe070c072d03abc1f3c4d3007afa158417264d540b234d9842b0935859aae8eaa26d8a2ddc0f5c8ae62612854aa6b3214611654860842f202f2817960b3203b523d9d96988ae6029e027c80c04a0bd0f11040047ffa21c82c0c880f445d0122118ec8c770ca90eaa26c221c000e440f3203b123b5d9a600f1b45c9936285c4a8dc766a90dca836d236e90d280d3206c901a6097b536050e284d3097fb051866b522e4c0b880b8e0a3f243001b6e8d2e06a9037789ad215571efcb35850b288b27427d0160495e84d6542b90517a6acd35566b3c39a89a601c9a0f8c4d300f5d07c026980f5b82b90517a6afd30a51eed34c20a30cd59427d12d300ec8876a59630778477dacb18773934c076dd353c76fc36b90db0869406970349cf8fc1d9911ae8440172f282451b8e8d2e034a01a581b260d3e054d24cdd0862085e023a023b8087d328a08028b2b452f01e301e8e0f4f03d503d581db48ec76698055289a341e7208008ae6155231df41076233a08028b2b6615930a5990e8572268ba297814be078c07a383d3c1eac154a03ce23b691d8e8b93054ba4bb1048c235d1d544d10447b023dc0e200e2a97fb4d0e0f5d04fa2d750fff42b083e2899a688372627218e819140cdf1169221cc99a8890b022e133e91cb4152245c981b611a5d336e080288d7422002e4c99d688f307358102408e80e37471d332895cbc843e57870dc787ffb336d1a5c06d806e501789178c85d605cf82ae91556867442c0818f80b228caa55390401434b0364c266e081f454da29bc7bd487ec46b53268998e58b21ffe8556455721604173e46621b5c8db2434a034bc0db52a4e08008b2a430423ffd10e408730b032203d98c00c73463b218f10c740c77063d0323c192c0688032a033981a160d1b0465212211574cbe144572162416be0b3205b344b28b708555c2018859442ee02edcdca43ffd153e0440071ba38e95cbccbd456b706e4820022ca90ffc0fff46452322d0c740c770639819040ce006840407a21c8155c9c520dce22e9911366ef6080088d6459523ffd98aa4c63431d031cc0c9c0672068501a30101e88722638823992c58cbe14645a2cc818ee067020730b2a43ff03ffd113608cf464ba31dc0c820ca6033801a100828af2f0b168aae864503258119c8400446b23ffd45a488720b032203d121c0c7642ae231dc673531390c740c8a064b0233908b821a848a70c860339034284410a1eb97c30401428c32d315cbca0914525014981b8e86e446e5a34b80d280d2b069781a581b260ddb06b5036981b641337040fa1651164e8a9b454d2106014de094a090fcb4a857313094547c3e281e760ea607bbcc18846b23ffd19ac866c466d296c50c740c7a031f019380c8c0c9a121c88ce8a0203dbc1e3c4bfd07ad214611726076e61f5a393c1d9496e1172f214a009f40dc746e5a3bc90d280d2f06ed836c80b288b2742c092bd028bc3dae1c148401446ba10d810dc0dfa65ea0df7828c21ff8192c0cd6066f833cc0d020d0703440233d151e05c2079ba18111726440b427d03bb928cc044e02f54bcd830421ff80ab88aba431505da82f12371d1b96869406978353c1b641557164f051842b082e4c5cbcae5145250149930fc1ff81ffc0fff45d31d018db90a8f8517a146116548ffe25d9214b00b340701078b81e840f4407a447aba137809f80b92220592b550af40e7a424812adcdb8c46e83a0a870997550a2f44db026dc1bf4cb4c1bef0400446b228bd0a30cb6e4405810d010d6047206f5837f80e040e1603870389811b40e2b427e02e4897200dee424a015e895aa89b614c906fc8517a231c09201b0625c312b55136c09b7037e2a9446fb41ff81ffe8adf0579015d80e088e0e42b0014c845a48c8a4645a19190c740c77063d019f00ce00684033602ab938a4292f1c480ba6a5aaa2b7c145ec7c944638124096c88eab03af26c18db852d85360c07c22d8f0fff43e803edc0e6c07d803cd01ef1157e15f14517a6d45147d1f3a96683e3e0a3089f215e7812c4144c097a44d7a264852bc267d728c557446b4100511ae860947ffa2a7c18668b0f458b8b971120e04244c3f08d646452322d0c8c863a063b831e80c9c0ca6032612a60d8a428bd0f224b1c4247012400a424b29472383a7c1e2c0f4691d14ae205c912c8d1cae075603c948e8828c32ad11c660e6f427e0eb79157d2b7a145e85186588212505a581b06252f839ec1cde0b92256aa26de506414611ffecb05455f02afc0ac01b2c07ad2172064b00e4f67f70a2f43d012b81136c09b7257e214611d9ecaf70ee34af8657aa146195ee3a4a1d1f2bd609f80b925c4f0b9295db08d74304a2c2816160c33458b847c8240099e828c213f08f7e3ae242b092b91118e076655198edfa36f11f3c73942bdc1d572b761f0c075495bb475a1cdf0b9295ab0b2a47ffb270c166c8a6624e5128e9757c1001145e8518459523ff81ffecab4452d0296c0e020e06039201e910b300b33026f013f01e748abf255ea123809203ae263ad0e7aa55b8eb890ac20f374a2501ff9431c146109281b061cf505184595218211ffc0fff654e22e58172e05cc0307030780e1c0e1f072f01cc0183407d2426f013f01ee48abf236c81ec50ac3286223740709028c213f2549428bd1ffe887302270141047fc372d712c100511ae8ffe250d22238112c08970226037ac0e42072c0397239a808120817023a023b891d04709071bb1efd133e4a5f0727a3ffd157e2f37614691af894b4a1c61d288e8f419148c8b4647218e818ee063e063981938194e0cae032d032f80d180cba067f8333c1a4c04c094b90518424a06c18717d28cc94b238be3c881c9a080088d64517a14611654860847ffb270c166c8a6624e50babd134c8bb2060fa18680ba04a3a44f58279c5e4e871e471fb240510e605080aa2220e811cc9b12247a0488820023ffd935e492704df924059383288216548b2b4469321f90d488d4e64e181a501a640b3646bf81b681bb40b4602d12303917ec05fc051740288201014f0107405485cc2221cc9c2c1c20942e1eda6898eb8a1ffe8abf072987415942007c62384876684c3928300f8d282a140c291e091c26c468993ae242b081e40145e8b2a430423ff81ffec9ae239091f3d0e82073e5d2890a348d7c21c624740e8f411168c8a4645a1919191c863a063b831e80c7c0c7303270329c195c065a065f01a3019740cff0348033c8199e0d2602601270c166c8a6624e50babd134c8bb2060fa1740939e8520028e0bc9d38aa2af7429e015d0547d26bc137e0e7664e09248439d428bd0c108fff63822144410e63d51183f34e002ec04d28200228bd1654860847ffababd134cc9015a7002ec8083c0b36460fa2f6c14cc0a0a04e5a2d2c2a4524e4517c2359145e860843ff03ff8118e049024bea236c0c180c1b07af326451116c9900645a32390ef48c77031f1248419960ccf069303c29141e063404f381438523cb2b03b8410011ffe888b46452322d0c740c770639819c80cf8064103380d3ed0a780a770407a7bb4247608723b870a2f579bb0a348d7c21c61d2883229191686464647218e818ee0c7a031f032b80cb40cbe0346019c019e40ccf069301300927c89eb24a3826fc91eac95d638221444089d094608008a2f4595218211ffc2eaf44d3216d017640b3644afa307d17b61bef420f0282809cc89cb422882d2c16a4054815cf0a2f649cc8f5846ba146114aeaed202c922c2c8cf611f2145ec92944e98279c92703bce0a1d24be0a3084a40284124ac379685f42496124bc59583b6e5d2eaeaf44abaaf7a4938f7a8517a143a47ac3bcd92421e121ffe85710299066614a5c8a77485315444375237590dd886940695834bc0d640d6a03584908828c22cad0c128b9b05cf03ebc1f64877c638482e4809bc0ed35097a12900a10619e0a3084a40dc40142091fe897f44c313169757ad3804afc10052a8886ea437621a501a5e0d2703580207d12ceb49a59583b7e16548fff580f82699166c8ab60533017401556858102c92d6c836c428bd091c04900523028d814760a3f02908563d0c9c8c9e464fa19410ca2863a063b831e80c7c0c7f06450335819de0d1f032f033ec196e0d1e097ca100511ae8fff6456122e1157c0560073f23a980e0c3e10444b0225c11e6047a0398839ac0e4c8e6e42e436a1873f23a981eee48af472781c187bd88f6f078f475a8a0201c181c9ef8421654860847ffa2afc91388b9605cb817301c3e073003ad03e581f5c0c1a0743b1b664274146190964888074583a390e8c073c03a2039ec1bde0742039c038bc0e7cc70902e4015841ce489bb027e3ae2881283aa891028e2a073581ed10ac2f8420a30c87e026f4875846ba23cc08f407310393239b9681a856102e433a18304b21c5185e0710909d0401446ba14613c7e484e440d810d810dc086f047b01c5008100816070521c598e12056102e4013001bee98ad42921214c1bf489a642eb010c859e405e24bc5328393a525b591a5c0bb706eb97d39f0831d690ac23c6e0a82484145e381c501cd40eba079903e781d16c75a7b550518638491d70237404c023f6227dc08028b2b47c51204c165686096416a2cfc0bcc0bce0715039ac7b601f7208028b2a47ffa1ca89038881b038b22e489006a2d244d32abdd0bb0053c059b22998902c2a3e8ffa8f4703e8a9405172414d30db104014595b202909300932049981be80e340e9e075783aec1676f9768fec47f92401a381c1c94078c07a3c802a3fdc801a3843deca3df91ff51beeacfb1bf53dec5eecc70883b8ab944767c2cad167e25920ee90b2a430423ff81ffe89a645d901760183e8b3642e847d0828c22ca90c108ffe07ffa3a390e8c073c03a2039ec1bde07380717839c909f80b9223e7a8b49134caaf745d9017600a780c1f459b229980ba00a8f4e2a857496590e73856f91f291f1e857a6fd147c703a0215e87c7c91842be2c7c30da195928517a26dc147447bb2b250401440f038dd5c4e38ea3330960a029e2d088a62478c82002235916548fff443984ca911ccc704180f820e809108b3642c4c4d3820022359145e8b2a430421ff81ffe85b202e12257d0b480b4b05a502d1c0804083a0467223290ae447914439822b911ccc70423b789cb87ffa4e15156494898e09043a8f170ae64a5d08d64517a182167eec76205058141811cc8c1f6098216259fc4182109822f5b5ef90c96464d218e80c7c067c066d05311d2fc2229145e86084b032287811740a474244228288194357c1b6e12ff12ff0d1a4347231dc0c7c065e065bba4782c48bda024442359145e8a32051b814405f16239a2a543cc44bc105610812c721859522cad0c10860943ff03ffd0850042a0221086f918e68c76431e231f90c740c77063d031fc0c880cdf068381a201a3e0692068d819f842d894c405af016580bf03a594300a15180bd005ea060fa2e9818960bae0559218b10b02058802c9236b91b5e8694069581b681bb606f202d1230cd0ba8312a0a3084de07c547088517a2ca90c108fff44452ff558748087302880269909a2c34945d9016d009e80c1f459b2291d14cc05d01100bd6884c3bb8083aa46de85c9051f959911c0211ac8a2f451b0144141b4235d0bbc147e6162a1b691b6e86940697035488de8891621ca047ca1d010bb616e4235d17241055605c084d41a5c0c0e46d581b608dc488e720f4a2c5c122e091a201408d3846ba11f180d422e589a507908db5051842520142026641f1235e410011ffec2b02364a18e818e6064e0ac78bcdd19168c77033802ae90a78080f443946c18517a32281116891e0ac7a327918ee0cf78d810a67155d0ffe058b0abb865db0ab832f50b110bfc43b2233c81e8235b4ea0df09c394c0f5c8f3f03e11113c750607b643e30235d7c2684260214084d47cc011f219940666068f819781a1e0c9f065b0346c0980147389b508d64517a87487c0e14732342823992b1e43a446452322d191c863a063b818f819760ca6032b032e819a4067003480333c6f808a335f170a2f4327232790c740c770645019700cbc43a4451b37c0828c30a7852bc235d0a3088e7047d113a18c6a14044aa503cdc1ebc0f670725841551a5c0d6606b581b001b0c06d80370037281bbc465d450b1134914ae8426050dc491846ba28bd0a308b2b4304a3ffd153e076444db810e88ca084262218c4d2846ba14611654860947ffa2a7c438c46384242014300b248c3342c4031780bc08bab516922d1819148b36431d02d7c0b6206720abd0518452ba286e258c100111ac8a2f428c22ca91ffe85c002df016f08aa645ef44070223c08920e470733820181c9c8b36482ab13490cf88cfa467da34b8084c24cc442f818e818ee0c7a034f0355c1b0c0d274645032ac0cc2065e065b0295d0d280a1b0357117f48ab40e366273a10e808b008af022321ca11c768a3b051f9b808517a261c459e04a2026001c71136c088b4268a28ec147e04a804e50b49871dc10010a308b2a4304b17510a580a5a052d814b80f420f3a62058415589a48d2e0213036180db00a5762eb218c00b248b0b1d28883883cf505290b110ac60a30c5bc43d50415589a48d2e1266236181b5606d80693a34a914ae8694069581a901a8e45c102c6414a846ba14610c128630028a40ec820021005145e8b2a4595a3ffd166c867c467d233ed0cfc863a063b831e818fe0c8a066b0337c1a0e0d1f06730342c193e0d1b063f086f88ac8898722c6229780a600f46079dad03c7506962c44db010e010e40eda4e762203d1a5c053c03688b3a176c005701e7d0a2f62b8226d80a420522051d115c40800860947ffa4155459e0d2e03b7235981ad60dde0b16226180870087202672203d1754053c0619a312d0e0c8b3c3b8423590c1087fe07ffaea0d0af8057e030603db9174c0aab454334fb828c23ffd8aac105546970361814aec55a1d41aee04767428bd136c09b712de0ebf8517a3d188a863b1e11ae8a2f428c22ca9140c0a160242014240a18450122a1214b01e8c07aa0763a2cd9136eea0e08008b2a4304a3ffd8a548a5a052d814b81e748ec6482aa10e81a5c06d806e5037780b248c3342c4031780bc08b9f05572482066fc41551a5c07c6059522cd90cf88cfa467da19f90c740c77063d031fc19be0ce606858327c18fc21be0304a3ffd0db00dca06ef01649186687b642c40312c18bc05e045cf9141d6bc2843a1d9d0a2f43ff0ea0d2b1e09b602ed3db3820022359145e86084304a2038111e044902380391c1cce0e3b4a622415509ec067c467da34b80c740c7a06ef019841a360c33560c04e68729c4dc87ffa2a7c08800e36421e010e812148b0b039428b490ae06e8a0f40445b0f5d0b2a58f88ba1d134c8b3644a902ec84402bce611ae85184595a18251ffe8a9f082aa34b81acc0d6b0360036181b5606d80370037281bbc0a576210906d40b24c14a42c30120818be046a42f021a9917568d2f05ab81ac080744c2060fc8b49145e860946452322d191c863a063b818f80c9c068c03480333c2b1e1473224d816490c6037fb03bc213d8140e291e145e860842c082c681616414a47ada312c183e850673ab0a2f43042261c459e4421476da2618499889b60693a1a500d5c44704645232390c74063e0327019681976068c06678563c098014731757a269909500bb216930307d0ef084f67bdf05184304a222d259422d24ac7a10e02c0c8c9e43282133918ee063e05d501978196e0c3342600145009a289570f054449025b01ed90f84040045953114114b40a5b22058e9442a451129145e89b604db81d99459e3b7e0f8cf2da084c042c046ba14611656860947ffa2a7c20aa8d2e06b3035ac0d800d86036c01b801b940dde220321e841ea60f3a6212a28580908048102860164908d48c334353231781a5e05e043580c9d85d5c14611ffe8a576150a235d550a098617541105d120e048002c92f9855d58bb4a11ae860942672133117540c3343180164909043e614235297121da428bd136c09b703b62b94476342359145e851850df231cd18ec863c431d031dc18f40c8a066f819500cbc0ce6064f832d887b80f6e04732563c87be0a57450d90fa5136c09b703b72b94476550f841d9484c0154281db909a2a13d4254216f87ffa10e8a6941461142c43a41d95051861e98563c874843d6450b0766828c2295d14370f2211ac860847ffa15f015f4057e1a7da2aed150e05d617bd0aab846b228bd11cc958f109eb0e900d4886a6426001a501a5e0d27036d01ac0442a100e44bf212a087681bb61d7f2ea804a52eca846ba2ddc0bbc42ef4473823e8873407a00a3f21b691b74869406990e9861d0428bd1ffe89b7021d088a846ba14610d4806c102352120452bc286c872e8e478729439121c985528871e1826863c88b7870706094296051f90db48db646dba1a501a560d2e0352036b81a8e0daa1eb541d583e110de00f6c8a2f43e30f2d9136c07a00a3f23b7d267096f211ac84260216086f90850042a0639a31d90c788c7e431d031dc18f40c7f06558199819be0cfe034401950195e065e064f832d81a36067e0ac7823990f8c147303db228bd0c108fff4244216200b120c1f61a3a28f809ec04f41107210e8098007a021912e91d695e269a08028b2b50f710cf114bc0530079f2ed81161606d0496585928517b0ce1136c22491dbf0a2f4595218211ffea20e4523a10e814140c3e030f030e8098004a10302218050a8c0aab45a982ad8166c89a602fc03bcd1dbe87844dc40766a162a1005145e8b2a4595a3ffd0a580a5e029803d180f540f3b617903cf90ae00532217b286f908540c73431e231ed18fc863a063d018f818fe0c8f066b019d80d100d1b0675819f8151c94730a3da29dc158e04f644090a2f5e5b2b36d0a42914608b03b60506608d283d010b7511ae851842e2051f9858a8db646dba34ac1a5c0dd2037a0354808f88b17028b011848dcd0b2c11ae8b8e0a3f21b691b6e86dc434a034b81a5e06a1035201b041b140d9f06a903778852b00de11aec2c7023e29f346a94235d122c20df28fd0e53046ba1825853e852c03d083d4c1e748f5745c910aa883c2c1e9448b82c5c12344028046928cc6149c15710ce48ce6431d031dc19140c9e746f08d7447381825816ec2044304a3ffd0c60416e0763210e90d9c1f0a14a414580c12869e06b3035ac1bbc09860619a2ea8c70c367a143c1f1a1434415581700d2e0607a3778806230ce0cc28662431d031dc0c9c0c8b7e07404608f90a2f4595b08a1136c09b7026e0148484a485de02e202e387aa405a2436d236d91b6e86dc46dd21a501a560d2e0697834c80d4206a40360836281b3e0d3f06b7036a81ba406f406ef036780d302377028c21825172420c0477523b594b7822da4e258295d0c200bfa050b0417d808c18c60f41091e0c108fff443988b4919148c8b431d031dc0d180ca65e6d4232611822c688482415f61018609846ba242c11ce091a058b8245c805008d3519882349084c407e601a83afd53221d921dd4ae511dad08d76116a239e0f4c182580f8c0b02104b076603f4235d0a30860947ffa2a7c839e0f3b03de2741083dc41fb21041082408f88d4f46a921aa90d280d2e069901b040da40dae037501bc014ae859246072303d4ba80622161f409e83b708d74304b080808f8c183462dc1d886a7a1aa10d280d2b0375036a880d4303a11ae85184304a239c8170105560f4a303d1a5c0b1706c30377845b8419611aec1da20ef10785123410554697035f81b0c0da7036c03778800e164a11ae847c4a698d52846ba239c83ae40b080fd06094317102e0607418250c61057e11ae851842c9305290904051445f308d7428c3016c80f8c1b4602e21b691b6c8dba434a034ac1a6406a40360836b81b5406981ea9106e814ae8481836d08d760da81649090424cc08d53d6a0c13415b60cc01eb020aa8d2e06c3036ac0dc00dca02c62235d0a308b2b4304a3ffd153e061003180317814ae85e04240828581756bb8345ab8109843aa403a0a308b2b4304a3ffd153e415e43080316c18bc0c0e46eb2375d36248d2b0697028581b7e0dca02f022ead167502e282ee0c0f42c6214610c1286d446d521a501a5606c103770f97852bc14610c1286ea46eba1a501a5c0ddb06c3088b8619c182536308b2b45d5105711a5c0db706eb83039181e85f002d12163116de2a4f0da9415d20ab3ed24697036ac2c6410050a308b2b6075a29780a600b3a059f01eb1821e411d4292105291a5c0dd706073051c607c18250db00dde41b305184304a352c1ae606bc03688373c1ba63b602093816491b5c8db2434a034bc0dc20ddb06e5830cd0c4005e045dd228985fdc28bd0c10891e0b162f81c19148c1f431d01624af74235d090405860469211a917d690ca0274212f00948f99a0a308609517a900dd18668d2e06eda1b441b9e0dd7034a0ed80181e86c181fb05184304a184081f6408c02c9236bd0db08db34695834b81a6406d006e70375c0d883b600607a295d0a122fae11ae85184304a18b80a280c0e43752375d1bb486940697034c81a8c06d806a70e8d82c94235d0a30860947ffb02dc1ed4bf3b082aa3ba91a5c0d86036c037281bbc059242c0812080b0c0b0b0242030cd0f828a57428a0317c0a640a1b03c4a1781173e40c14213086f9441cbe61463b218f109500c77063d01978196ce91e1ffebb835d1e8261c1564be90157ba563c12aebabe7b5a1006080286096058101f9813c862e1ed68c0e8595a18250b0c059246d721b611b6486940697034bc0db40dd706e583039181e862002f805be02f04235d0a30c08c02c9236b90db08db3434a034b81a640d4606a58375c0d880c0e452ba2fdc09028be611ae851842410121014ae86c146c321a501a5c0d4606a58375c181c8bf745f306094a450c33846ba11f11a9e86a846a921aa90d280d2b0697034c81b5c06ea06a3836a81b6e06f0202e101a482ad0188304c10050c12840c03d623039181ec061462d858c8304a16490c420c3348d6a3309ea9147e846ba242c11ce401c42ef02e480f58147e42e2036d91b6ea0df4695834b8122e0461048b037480de80bfa0318c037846ba14610c128b1a058b82468122e0aca0619a295d11a4a331031101428353c22da0db010c60b25051860188285c17546c2a0a3086094311017c40be40a57445b21b091a561a8a0a30860943522352d1a9c86940697034c81bb60d8606ed08b74619c235d0a308609425b0ffa41ed4954a082aa34b81afc0d8606d381b601bbc400702c922c5c123409170619aa52052bc2cad0c128fff454f8ffe841be20e106072303d0c420c334587a2fd8aa64235d0a30860947ffa2a7c08c00916106c0295d218c8c0e4607a189017ec0b0f5d34817d050d4fcd90d280d3a035201ad00d7c06c10369036b80dd43f3c1fcd841551a5c06a006ad035981bbc09861fe9286f90850160643af0b2b4304a3ffd153e3fa502c92ff09181c8c0f431088cc118668b0f423002fd874e2553211ae8a2f428c23ba9770689871fd921184122c0789452ba14387d2005080ac78bb6c77f414610c128fff454f811003b282331043f021dc12368524028b04a142674235d0a308609458b82468122e0c33452ba285c4602ee0e11ac88d74517a14611656860947ffa2cf80f588eda46072303d0bd03f55458b82468122e0a574469a234946028a06031101098113409cf04c3830cd1dde86ee46ef234ac1a5c0d7a06e9035cc17f684e004e98277d09503f674439823990c9c8c9f4a9aa18e818f40a3f0330832fca3fc23590c10a2d246452322d0c740c7703270196819760ca60ac782399098004d2447fababd18acfc2e11ae8a2f428c218251ffe8a9f02c92188446608b0f4230824580be80ad703c0a295d1dde8a1a4235213c80a1c098702130fa402b1ebb120f400fff54c908b3c1dacba81770708d7428c2349c1a7c06ac06ad81ac80d6c06e103740376c1bce3ee244cf828a87e0484b104b30fc69162e091705fd8fa44444c88d343d62353961ce303a0c12bf1143080846d1a5c0dd7082aa1eb117f6303a0c128c3342ee018c50f40299217f508d6430423ffd7c0e22d2460fa3229160e480a2b1ebcde7d248401446ba14610c128b1a058b8245c09180c3344d9a26b9177604c244c38285c59f68a57420501eb10d848d864695834b80d4406f206a58357c189488d25693017c445b4235d165686095f6522c5c123409170619afb491a5c3ed145dd2fb2c167c24cc10b7a0c083d01055828c218251b0c0dca052ba311c2f04fae0595c1461165686095f492fa687d3e105546970369c0db006e006e5016497d6e9b1f428b031180bc08b72177504014595a18251ffe8a9f0220043190c200b0f5f51021f8103e891b44590118408d4896b5d3f82cdc176c0bab0bc1040142300211c48dc10050a308b2b422001031f4ac146116568440042d8933110fc0b3e0a0e896b9f4221e8126641939193c8650431d031dc0c7c0c8a032f032dc088884c008dc2af78200a235d0a30860947ffa2a7c12fcbe6146af2357d0d608d2b0697034bc1b4c0d86036c01a980dd805924469a1180122c0a57431202c3d11640ad7040fa303c3d64357c20aa897e4763a1099dc0487544bf4242c2c0c883a0c4430ce0a3086095d418f84c1d7c8b92026f046b10d5c8d5e46afa1ac10d280d2b0697034bc1a9e06b606ed835a81b7e0d86036c037280dd80c0f4607217a07c720592462d830cd0c40062204cd0ee003a44235d145e85184304218251ffe8a9f02c08188418668c4b05fb831680c5c074c44d78178114ae8e9345cf82ead140c048404c38142008f88e964485813c85d888a460ac7a19390ca2863a063f8347c1a3cf1e62988f2da7bd80eaa03ff0f8310fb490a80f6907fe1f0423cb921503c6e7c024be60d188d1e431d031fc191406514399211d028c240947bf43df5026f0f688e0cc42a03d94235d76b21826123e54fa1aa4e96274ac3d7e1bbcf7ba0cfca1c6463f831f89b6c2828523c1825365c40c60a3087fe07ffa15040ac03dd91eda23abc1e8e0f9707cd23e7c13eee8a6145e84dc02160ea0c2a543cb67ba707fe074f01e301e560f2e4799bdb88517a10b025a23a511e620ee095e6e8a33028e027a813cc0c8a4645a18e818ee0c730327032b80cb40cbb066d81a300c820648032b019c00d08ee9a0a3089f7028c21379d17c3e39ed5415790a7805444139040145c90181941c2a0d842103a7683ff0ed481f143b875ed0a24a81d3e0eb65eca8518828c21ff87b368e3207238f654399414610ffc3d93429601d400f5089f7026f3d7983ff012d81d543d5b50df231d90c788c77063d01950193e0f8b43d00146113eef5ea145e860844db01438148ea1d7450505819183e8bb2420b11ba7ad308d74304a2e380b88147e4860036d91b6ea0df4593a34ac1a5c091706d50483d0c6016327accf54e16a68a0a0943079003e10563c171c05c40a3f243001b6ea0df4593a34b88c2428bd7a9484da04db01ff80f400f8b48128f54076fc2e483d6477b87ffc2e380b88252b4860034b81aa4e95e0f8c07b643e201f08796e3cba1d418e9444a5cbcc4179ba3229191686464647218e818ee0c7a031f031cc0c92064e0653832b80cb40cbb065f0331c19d4068c0320832e819960670067701a1019e40ccf069305555080088d64517a2ca91ffc0fff429e0150814ee080f459b215d1158e08721e650239979fc85200519814703a36b01d0487022f913ac3d034567016080828b37742ad163587ffa2ac90aac85d002ad33778517a2ca90c108fff5e70a28dc0a3c1d1b580e822f909802e9704af0f3a4156485d002d30307d0ad48626022a2471830423ffd159c0582020a2307d0940062648e30a2f430423ffd79ae8ace02c101051183e84a0049fa1fc8517a2ca90c108fff4559217440ba005a6060fa15a90a24045405078a47859523ffd160c08a60559216982b5428bd123c158f4327232790c740c7706450deed0a78eeb20ffc0f161dd5879683c801001145e8b2a430423ffd75063a5112972ea00776c863a0639832180c92064e0653832f80ce40cf6068701a300d22158f0a398bcdd191686464647231dc18f4063e032081920194c06620338019e819fe0686034801a28199e3c5345198147009ec04f405ff0180078e48402029e011580a908a66059b2f1e143d6bbc802a801544187e307e11ac8fff4473283f110e6055011ff0400446b22ca90c108fff4407a22f810e40a6702a4229dc3a360b3644732f17808288b53423f0174078ac155a08008b2a430423ffd08240b4e179782ab9183e8ab302ad062c820022359145e8b2a430423ff81ffebbf11e0f8239911563c370407aa97d10e40a67020a229dc166c8b4e02d402ac90c028584461f01828148e8a1e0bf508d64517a2ca90c108fff429e0152114cc0b365de40307d78480601461d0291d0a200486048786ec154dc235916548b6605b58e1882af410011654860847ffa21cc7824080f422b0860c5e5e0b3645ef8bd7060fc2359145e8b2a430423ffd14ce0548453b82cd978000414423f023ec15648a4742e801698218e307e080088d64517a2ca90c108fff420902d380b502f2f055921805183e88fe06298a47820022359145e8b2a47ffaef5811cc887302820ef84101e8a670229010510a9084a037170b2a47ffa14f0430620fc42a422cd90aa005511a80a17a861fc28bd1654860847ffaef1d0a780548453302cd943d6855002a88ef20251e307e175c841608008a2f459523ffd101eaa5f44390299c14ee2197059b226fc117c04a005eb8746d1464272e145e8c8a0445a24782b1e8c9e463b8339819ee23880b030444828c21e6975ae89fa04ddbb9687ffaee287740bb9b44c3810e9ba6c10011ffe880f4533897442a4410011ffe8402029e04864aa84235d0c128b8b05c30df0521800db74593a16511a5c0d5206ef3b549dbfa261c0980ee120a3089f707553b6189bb3a339dc00ed69795a5e0821d22d29d1a0fff8517a2ca91ffeba3d1d47228fc1466051c04f50222d19148c8b431d031dc18e6065a065d8336c0d180641032401a1063e20b364533015210a78132a1bb481301d19c1e81dadc2c2c08b02b6a18668bb60b452eda0b4507fe1d6f0f8b86a901b601bbc0b2742ca2705d1234706216ee3ae9081283aa81f143b4b4723baf39da3aebcd1e2c0f4e764f3af3446ba28bd0a308b2b4304a1ff81d3e0f52459f01eb175b884de1983226d81a5c0eda46e98375c181c8c0f5d498ea70164e85945d6a2188417f688e708c7a2468096247b6145e851843ff016f075e68e9f07a303d490f540f3b5d6e2531109bc09b60290814881474067c467d233ed0cfc863a063b831e818fe0c8a066b0347c19cc0d0b064f8346c18fc21be0b162100111ac8fff4439021cc101e88e6429e0242c59d0a1c142b80312c420a8f3e42eb04b24806428bd0ffc3ade075b0eb7109b409b6082aa3b991a5c96e60a3087fe029601d400f4c07a844fbbade9983234b81b6e0dd775a50518426f1c199d638409425f28f8a08dd3ad387ffa3cbc74681d86362c518e1d54706616568c0f46072ea4c75380b2742ca2c2291bb6869406e396fb846ba14611656860943ff016841c8e0f1607a303d381e9e0f5243d502cf8750614c403d6227dc09bc330646970374c1bae0c0f46072ea4c75380b2742ca2c2290c420ddb437721a501a56136346d502fed0b188a2602588239c23da463e0c128dae46d921a501a5e0ddb06e5830cd0c402f1a0c128c5b062d02c9d2010178a0800ba60746105ec0c050688468b218e80c7c0c73033e032cc26dac20a0cfca1c8438d043a441d3a351fff0401435221a990d280d2f069381ac0103e894a201d04014376283851a5e084a4afb0401436d236e90d280d32035201a604998e8b21656a0d80607a2f980b448dba574f234c80d30933212a6bbee16548fff42a4a92f10a948a7a235d2f38180f06d806ef25a7828c2548924f686d84527928d846b23ffd19ac866c431d031e80c9c06460ac784b288ffc52307ffc3ffd2a0488720439952b8a95025d94bc80953130c0400866fa19c10c740c7703270322c2b1e222e09048be60ae0540e0874e6be0800af0112f9880f92f226188837a1b057444361a257e11aa0a3089f71bdf05184a9121d091b5c86d8426f012500d280d2e082aa1b68a3f42b7c1ca639df0384028bd1ffe87c21cf481e40741a851c027c0e6c90ac021cb022328719bf14e8187412e6ca199c8c770d210fff505425b54ab8c28bd1ffe856002232872c438c0c8a4645a19196fc4863a063b831e80a3c0a0b0503814180cb40cdb0346032e80ce006860345053040982054e10f70e400dcbc28bd1ffe8490051d8e6c90ac0079010e5887186fc48b4a145e8fff455f8e749147e04f8022326e89cd943d7915e61d061ffe85d205e98c3f9cda8111919148c8b432326e880c740c77063d031cc0ce40670032601c200f2007ae446b218211ffe8af31cdca15f00afc07415c9305569cd92233d414e889e2ae10a2f42480e6c00f5c8af30e811ba2088908d64517a18211ffea5a41bf7213f80a380a3b028f028c814160a0702830741572fc8abe055f815802be207fe1cc70e64c1d6e0f2e07a901f5873183eda1f141b2c03c883aa873141ef20ffc33b10fb507fe03dd23d690b900f6f03830393c6898cfee19168646463b831e80c90064c5ef7044646452322d0c8c8c8e431d031dc18f4063e0639832180c92064e06538196819760cbe06638334c19b606720675019f00d180691032081920194c0cba0669019c019dc067a067f81a180c98066c067901a08199e38a71c68257c4080088d64595218210ffc0fff5c72826f872408af702be02be80afc070a070b81cb01d5c0f2607a301f280f9887ce046f03d790fa0b5e142ab215840b9005d11a2602cd9684007415c932e4b011948acf0413053685952157114f605b605b50276845fc1001119e88ce44130203d1076d3ee080088d6428c22ca90c1087fe060fae3f910ce086a0435837ac1be40dfe0381038581c3c0711471381c111c568dfb42b08172013ec344c1c8002cd9175c0aba44d3029d9a2742ca941ee3ffe080088d6459523ff81ffe88e642c4812215ed08bae05d902cd9098205d1107282639101e85a805a901170156488aa056382ba815a61612080088d643ff02238111e0448037b038c80e400e47072b8397c0e6487340725a1cd91194056102e4038b96898d0821edc38cd4af89d05859523ffd1c161d0542a70e30c28080aae42e88e30059b47415280838bf5c5c07bc859523ff81ffe8b3642e8814d00b0846de0a3087fe05af03dcc1eee0ea6079d83dbc1c9e0706078f01ee91eb48b92026f0cfed6608687a70c20f6e03042307d1c9c0400446b22ca91ffeb88a0705823990a9c3890453382998101e8b36453d0152516be05b202d83863859523ffd155c8a8f42a521744ae0c2ca91ffeb87945338299815160542059b2382c080088d644732203d70f614292aab0b2a42da2f7682002235916548ffe07ffa382c11cc92dc42a701611159c0aae42e88262c166c841413060203d14f4054845af816c80c58890e107d0400446b22ca90c108fff47298e15510d60472060fadd3d41c41690569c23591654860843ff03ffd695c384342be02be80afc35e15b708e0bd0ba2252e45430170516be2ade11ac860847ff02399183e858902442e0784a5cb8361c17a16113654e0aa165487fe07ffa2998150c05c145afa105859523ffd151e8ab2453b9386820023ffd0a640a8f441d8203d117ca1e44260abf4466ee89d7134f0400459523ff81ffeb80602ba214c8701a0548441d829dc101e8b3642e8824fc1564856616a70b2a42a2084155fa20bae02608bd8859b410011ffc0fff4d950117008c805840407a299c0828898b156508d7428c2182509283042082aa30cd1a5c0d5206d581b6008f885863c3b0fff5a48215040ac037c2456fb7e795168a2f87c7adf400e101d0542bd160b820023ffd19148c8b4323218e818ee0c7a06398336c1974067003360c9190a9485494533829e8407c2359145e860847ff03ffd0af8057e03e4215d80af40f7b43a0a14c80920499a1ca6dede29a02cae1654b037130b82cd90b64269e1ffc0fff466b819e0aa9c2cad0c1287fe07ff0dda9167e05a002f302f38179e061606170389c1c540e6b03cc01f380fb48faa43ee287181eee92d110f082359145e851843042111919148c8b4323232390c740c77063d018f818e6064e032d032ec0ce4068c065301958197406700348019b019e40ccf1b3b813040ee89f721045a8410098c89ba053b8dab4183e849a05d7013f0172421050303296496a0288e646eba27ac1a5c094643bf2516d4a343e281d540400446b22ca90c108fff5ba6a21a810d60471023908b4919148c8b431d031dc0ce4067c0346032e84208098f460fa1744166c8e0b45d7029dc55d41e800ffc0ffe1b8522bdc0f240f9247cd21f45438c0f6f50e9823590a308b2b43042111919148c8b4323232390c740c77063d018f818e6064e032d032ec0ce4068c065301958197406700348019b0199e367702608822d0ee2a10405af029dc13740c1f569602eb84a02a10506d721b6111ccb501434a034b809e206da06eb8168917160c0f516a02f9c0f7c946c1ded060847ffadb4916ee36d703c80111919148c8b4323232390c740c77063d018f818e6064e032d032ec0ce4067c0346032980cac0cba033801a400cd80ccf1b6d294b96dc2367702608822d4208098f453b8307d0a908bae43cb08d6430423ffd0af8057e02ab21509a7dcdb500ffc1d041f6d36d403e801e690f0c1ff817243e2e0ffc36a946ff8385c0e24871650e3087840a30844646452322d0c8c8c8e431d031dc18f4063e0639819380cb40cbb033901a30194c0656065d019c00d20066c06790333c0e0cb67702608822d6d0037ea2a5418b918072d87020041ff86cec87210396039991cdca1c61b4e8e4f8517a1461091c0490677921d3028c2111919148c8b4323232390c740c77063d018f818e6064e032d032ec0ce4068c065301958197406700348019b019e40ccf1b3b8130441168e3a508201319131e8a7704dd012686a0284f11a5035c69b2a8a2f8517a1ff81ffc361a07d5a1f400f340f3607db287180f78b65251692875c19148c8b4323232390c740c77063d018f80c9c0cbb0346032980cac0cba033801a400cd80ccf0ac78d6c11466186b69a108d6428c218211dd489ba10f0811193ed49b7206452322d0c8c8c8e453b818e818ee0c7a031f019380cb406720346032980cac0cba06790333c0982210402632263d183e849a05d70841411ccb50142788d2806b7c8a2f47ff03ffd14ce21000547a15d113ce07894258846b126960d5f469729468a95062e5af341001145e8b2a497cad2c00f20044646452322d0c8c8c8e431d031dc18f4063e0639819240c9c0ca7032d032ec197c0cc7066d819c819d40cf6033e034280d180ca6032b032e80cc40670067701a180d20064c0659019b019e40ccf1aec254a861921325459b228cc13dc35db1aee212a8097489360407a29e8aaac23590c108fff42be015f8557c3db98074c7c414ee34fb601d0a2f45952d55109e2052005198d6a16b6011ba0fb901304166ca10402632263d14ee049a1a7d823590c109d05460fa2eb8420a08e65ade8c0d1810c3ff81ffe8a67024f08400151e943e02ba2231c360c294646970375d20a410011654b4960407ac074166c85d81a7009a7820022359145e8b2a430423ffd1edc054e0e82ac91916bc05961abcad63411ccb4e01a718269d183e8b6705af81748388804c84407a251913d6c056080088d6430423ff81ffe846c1abf8203d14ce1c5213060307d175e058a66ef060847ffa2568134eb4e309dab01a846b228bd237404c1108201319131e8b9f1ab1211b06ad8094644f5b4f787ff03ffd14ce21001306016281ed6b3774b89817582f041001145e8fff53db0d55913d60ac705ef0251914ce041214161b9c9a7b2d29839e4100111ac8a2f45952182169e611ba0fb901304166ca1040263212686a020f6e02a707415183eb5150523a1898189e35290473212216a6e080f422e01e45a7b4100116548fff42010299c0824049e0dce226f817bc0ac70569a15c46a4422fa11ac8b2a42360d47d093c350944df06f4c13b485b6388904004407a251928d805ee1a7ba113809cc88ca445d89bf846b228bd0a240a1f0473226fc6a1209464a36017b869ee844e09cd049e1080050c0287c34f7446386c1850c01dba145e8608453b8d3ec183e8bae63ab08d6430422be80afc15721e3c05185a522125073f4d3681edc3246446b228bd0c108fff5a700d38c183e85d208dba2c1c186e08e642880a478517a2ebc0a22269e08008b2a44ad016d80b641c44101f08d6430423ffd69a0857c057d015f80aac855c4543252c820022359145e8b2a430423ffd6986080f5a4b228dc0a2005111a4f08e6846b228bd1654860847ffa299c603a0b36453b81760388885b204d3a4b54146e051104732307d2912883e0f20d29e0bb0257e19148646431d031e80cf8066c0a951c2983e121e1882aa551c837c14610edc8e7e427e29928c5c854a98074307d291205d21797a30fd156484c845a7af7d859523ffd0a78301f059b2c0dc90cc4be5080088d64517a2ca90c108ffe07ffad12c682e88670435021ac08e2047206f5837c81bfc0702070b038691c3c0e270382238ad0ac20af202e40d13068400dee42480221919148c8b4647218e818ee063e065d819c80cf8068c065d0333c4208098f460fa1744166c8e0b4517a2ca90c108fff455f82eb815768aba462b8313c14ec05b60523a269c09e211ba0f9186fc9a1a05188200223590a308ffe04470223c089006f6071901c801c8e0e57072da397c0e680e4b439b2158415e405c81a0f839396866852866d734200717214611ffe8abf02232322919168646431d031dc18f4067c065d019c00c9808ca427881379953cd06828c428bd0a30848e0248038b913f4118044dd22d78e82ad02d0cb08cb2431d031e80c9c064668090f1607a3158f8200acff446bccfe50cf88cfb431d031e819140c9f044323ffd68008abf08890f6e03c7158f99e18f1b844b0225c4694146109f8cec2506acfda1764bda25fd8bf12145eb3b3424701240281c33b1075503ffd1f1433e807af03c681eb48abf43a733e4073701c5860983a3a0b90079007ffacf45157e33d419e78cf140a30a1d3470b81cb00e8289fa0e05226e88c04381c1c94304c1cf70f3b19e32235d0a308609461901c301cb4047803a1227e88a84cf090e0007221826073c8200a235d0a30b3b9444b0225c1c5e89fa19d088d2828c2ced913f439fa237407060e050e7e83c80ce344434cda83da41461165684de1983234b80d2c0d5f06c9836dc1bae13370607225fd15368b5b672d06a446a5a35390d280d2e06990376c0db00dda02ca2c228593c1005165685a245b782dcc0bc48a97454d220b8bc543229191686464647218e818ee0c7a031f031cc0c9c0ca7032d032ec19a60cdb033901a000d1806910653019581974cdd20c10868c03489d918669019c00d20068a06678c9112be2336a0755334e85299879828c22cad0c128fff454f81798179c0c2b02ce016780c220c2703ee21720181486ea46eb2375d0d280d2b069701b841b7e0dca05d582f19177e89ba17750f8a0200a14611656b33b452f0297c1c0e0e4a03c603d1c0f5885c8054ba364d367c0d2e026f05bd99834146166588af7070b81cb01e4c07d042e4013f00a308fff426f05bd81edc8abf654f051847ffac979157e3275192d01001145e851845952182165b60e6e079b01c5809bc1e55198aa13c413e404fa03c4acae077f42cad65ee8b5e19820555c660c8d2e034b0357c1b260db7099b825fd15368b5b0b4508d7436c1c058595a353d1aa486940697036481b8e069606db82f19266e05a245ab0a9b8517a2ca91ffe8b365045a2d180ba204c8424d02d48156485811970a555d26968d4f425401a505f8886ae06e3828cd858c2cad0b28900c436c2430116e446fa11ae85184304a1720367c32c344ff814000a0407000391023ac11de0c2606150c13009bc073c4ba92b6d020de976f46c3a4658bbacca2423740401446bacaa1112c044c02048205c08e808ee3c8732ab059b2cab00982210402632307d093c0a1f0407a291d14f6bcd60958bf121ffe85d1049f04c88b7b02ca91656a85a194982cd916bc1363434a01b681bb605a24c3981651164eb08a46eba98211a5c0b5706e50bc6859523ffd168c05d102642126816a42608055921605824c10050a308408040b0137809f860d2165697d343752375d0dd886940697034bc0db40dca035801689178c8b57201d04004517a2ca90c10b0c9059b2c77d0a400a3318f881304420804c6460fa24d812e4096e05d70203d55368a7b17b4231485b7415380a30b1cf192ba1f4509bc04fc3c7f0e4f03de21c181e3c0518426f013f0609816f6142d01db96490309b45af0c739923428bd146ec5ce1654afd31fff0518478d81ec80ea40f5f03ce01ed01c14072607af03da9640404de0f2a813f02be20a2f430423ffd63a40f5a4e0c82afc0e7cb207190e013041db6a10404c7aa181183e8b9f0485814480b120bc64244248611174488a16548fff44cf8bf115fd8b213059b217445fbc132216548b2b45af017600b6c136342af21a500b1006da0593a61cc2d1428bd13ce09eb03c1270543bc428bd16548fff586482cd92be231d207ad22afc63be84f105198279813d4078243bc2c7c10954c07a080085184304213041db6922210820131913740c1f449b07001101e8b8b0903229ec507636de145e8b2a430424c9528022f3205af8130442080c1f42af2bcd418ae291e0a3085280529971885c9b0e5820022359145e8b2a430423ffd62a48a33051b8c5cc0982210404c7a1319183e8b9f02e882aa809340c4b02890287c166c88e645af023e85ff008ff4407a2268106e0f7707c5014610c1287fe18c8229480a540a5612d2231c818dc31634a2781c481ccc0eb7079703d481f340f664787a30cd15be094657fb23779089c04310697041b074541e801eb487fe03dd2393c1d4c0706028c2c61913741dba08028b2b47ffa2a7c08800bc646e3a1b910d280d2b069381b681a660d3b040fa168910f40538099b8836820022359145e860847ffa14400a2208e6460fa2c1c0ba40c3f5797a13210ab084125e1b08d64517a18211ffea10404c7a1319183e85d105550144818a6144f04732180911feaff85efb0f3b028c22ca90c10860943ff03ffd61da04c110820263d098c8c1f45cf8174409340c4b059b22d7862588a520295029584b488c7206370c1480fb40712073303adc1e5c0f9a03eb03d9962540c334a450e8a83ff0c4a43dd41ff986643e281d4c0f5a47bb8c3c00e0c0a2f5889251cc60a40a474278846e8178c8dc746e521a501a5c0d2706af825fd266e84321c5f0f6f0727814611e3c076e44dd05b842aae30e64463814610c1287bc43b7226e8178c9b0606e3a37291b9686940697034bc0dd00ddb06eb836c8186685944593a188461148c0a44f98bfb857982bc861381ef2133e070607c50146161c884de61cb0d321bb510a81cfd07fe0f750a2f428c218250ffc30ce4319029484b488c720635831b8148eb05203ed039981d6e0f2e07cd030cd09ec0e8a58210efa83ff0c3183dd457b515e630521d150fff42e8824dc2644c2e91cb40eaf07cf83d7d0a30b04c03a12c1480fa28af2027e170a820022ca9610c080f580e82cd916bc0eaa18548f5a85e321789173e05d602642269d093404a823590f770517a1461614284f1027e0291d28e61ef21e3c0e4f18260c26d2be2b0521cfd0b2b473f2c1480f78987909b1a1a500db40ddb02d1261cc0b288b2758452375d1a5c0dca2573060946072303d18b67dce106e0eaa072783ddd840428bd13de6fe20c108fff5834a2d7812b409a742eb02ebc0bc48c1f46e3a37290ba406940697013211a4e0d5b06af8126860d493371eb513110a310a2f428c22ca91ffe8b3645a3017440990849a05a9024f80ab08581182b213c409f404fc0523a51cc77f43d694c10304c078f305198268a2f8517ac1241cfc87bc427c2ead828c2125015e642a216568af20c3c830392018859445b790c086eda37790d280d2e035701a584998100e44bf21298129cbb3a16548fff42e8a60d8595218213ee4208b426082d7c4208098f42632307d128c89c7046b23ffd1574855e45530162411fe239a1ffe8a7743cd095a02ec09a787ffa1744127e13220c108fff45d7817605f8a307e0800860843ff0555514f4083b029e148f820023ff81ffe8560022326dc841168c8a4645a19190c740c77063d031cc0cb40cba067901304098c89360407a29e8aa9c10015fde3ffe08028ddb46ef21a501a5c06ae034b260284c7a13191554a586145e860846452322d191c863a063b818f80d180cba06678291d09a005115ef904004595218211ffe893f05a90203d1564841e061b8bcd460fc2cd924a24e6e145e8b2a430423ffd176405d8060fa2cd90ba4050605330be7c523c2c1c8dbc2359145e8b2a430423ffd157e088b46452322d191c863a063b818f80c9c0cbb0346032980cac0cba0669019c00d200ccf06930be7811cc8510096aa2ec80bb00c1f459b217480a0c04c84523a2d48186e2aca145e8b2a430421ff81ffc0fff45058be2d146e147304d3a31380bb00634459b230dc186c04c845a90ab28200228bd0c108fff4523a52240a2208ff460fa17485e2a04c8461fa104809c8251a4208307e115c232a173e1782098426be1654a12b1fff08d6459523ff81ffe85b605b5815210a92862c4533814c8121c08ae04650574820022ca90c58855e45b5020ec29f42ca9168e0b4b131d0a2f45f78287c4ed42fb8300c100111ac8a2f4595218215e98095b4257210780b68055e42c48315c11cc8a0b148f0400446b228bd16548bef050f8291d14160a070473226f80b1209db4316220e80b6876961a5c0696099ba21882fd0601967706048aac0fff97978c1f830423138189e157a165485b102db09768517a3ffd160e0a0e11ff0a2f448f0247c147e5442080088d6430423ffd38a48ab2455b02c1c0c3808e6578c81221107404ea12bf095304b7097dc3dda2d4e1ffe8873058382ac911fe8c3f4535af0d834a0d3e859522d3c9cec3ffd19148c8b431d031dc19b6067002a702ab910e6533a145e89531169225d919148a332327152a12ed08d64517a2ca90c108fff4445a32291916863a063b819380cb40cbb0346019c00980137604d321349146605100288812a812a611db44732307d166c9eed058382d1c559413c9762428bd0c10860942eb02ed8134c8c334288a247846ba182512340630145d04014595a1a581b6ebb1a08028b2b469381b68103e896a0b4508d647ffa222d19148c8b4647218e818ee063e0327019681976068c03380333c1a4c08e642600b9d910e614735d2f088b48c98c8a8a398a478595a12d012ce2e9e0b45094b02ea025fd0d5c8d5e434a034ac0d640d6a04c3099a8200a1b691b748694069901ab80d3057ce145e860843ff03ff81ffe850e173b2269909a28c4e031a230d8186e05d804ab87bb455942359145e8b2a430423ffd09a284d24519014400a2205d804732307d166c948902e802f4861fc28bd0c108fff428702699148e84d145d90176012ae0c1f499507bb4187c061e1565209146970357c1b6e04be5712a252c1b8e8694375b2091499c2e258200a110041228d2e034b036dc103ead621712a21d8087c987e145e85184304a3ff81ffeae275293231c818d4063603e901f501c340e1b072d81cb80eb00f2703ca01e900f900f920619a376d1bbc8694069701ab841481bc3110c23a190f6084260248013e00ac00ae61552220dc5a8a964f36b92e2203952cfb8595a17895ba82f1a080288d7428c23ff81ffe848e0525829385c008867021b021b810de08f6047b81bd81be60dff07030385c1c368714024a037bd0e0c8abf17028382910aeb41e165685610b6b2824559e4b1d21ffc2dd242130b7bd1a5c0f87446ba1461124e049416f18b7b511e60e2f5048a215c0ac21c9a1abe0db72bf108d74304a88611a5c0d520aaba14080e78adb3042b8f1b8595a39680e84a2185538a215c1a5c06ae47afa37280d28056105e3217890db405d405db85a287c303ff85b98872c07930b6603e44235d0a30860947ff03ffd5b4089fb0281037f80e400722074d83c5c0f288f2a0799023ac0928073c56d983c6d0ac02db4567e0f1e8d800f368595a158437868d2e034f035ac1b9418e142f121750176e05a2436d236e90d280d32035701a60266ea9c61ffc2d9b16c9a38cc5b301d621ffc088e072dab4dc2aaead4f4b70a15856aac100511ae851847ff03ffd153e044016aba37ac0e420724039721cc01cd40409040b811d011dc04940717ab5615ab885611048a34b81abe0db70afc2b588087c2d6c434a06eb50ba80bc643722987d1a560d3b10ef0fff454f811001a7406b406e3821dc5a148bc644c9acfa869f234fd0d280d2b06e381bb8b6c43ffd0e4c8560167e0e4f8d800e6e969b8b54569ac555d1aa48d2e1692a21887ff0b4ccde1c555d1a9e8d524b70a1a501a5c05610357036dc5a2e88621ffc0786558f222ec119c8c96464da18e818fe067c03460345c29882cee495705184248a62387ff0b4c51a5c0d525a5b0d5f06db888615a4ab4662aae3e1e0a308ffe07c921f4509281b060e8504a423590401446ba11000912083f021f26d711a7c894a041501a500d68b42a5a2e15573a0b0d4f435421a501a560d6e1686825ed40e884b202ea19dd8595a252c0978551a40e885d4133d2af72c5908d7428c23ff81c368e1f0475012501bde8706567e06c0038b42b99658c1c25670c2cad0ac22cf2103a2168909780bb7094604d884a5817501336923d178d0b2a430422fbc0bf00c1f45e90b3687ffa2a3d0a928a6602de0221d0aa487ea598ca52b46970361820de0f8659970a2f4dd102a3d19ac8cda431d018f80c9c067c0346034582b1e088b4a62051cc147c87ba550aaa8f154ba933154d236ea11ae86095659227fc0a0005020837a1b050d848d86434a034ac1a5c06b606b50357c44309bc3098b06690dae43e19656428bd09f01ba2122689185297428bd550a842615478b29054542a2d164f07408de1a4cdd1a5c0698554ba34c86dd41001145e8b2a47ff0b031092c092e049781be00e300e9a075581d611d64075c03a8ab2201d2e89e716448ab383af42b99639410050a308b2b4258828982358894a04a586d71107e1bad434a01b041b8e0a5744cb02648132e274a42f0234b8176e4bb611ac89d3160a222e858928d2e06b981af009c22c4b162981d29536208e64327232790ca2863a063b831fc0cc20664068f0222d145e8608428d028e813b489cb45f7ac178200a14610a1004a40274225ed105604b236b908d6561e0518846b214611b0c0dde154ba1b690db886940697835d80d7404e11617a32290c8c863a063d019380c9808e64467aa6c41134074a428401290274423590a3086084304ab05811cc864e4328a18e818fe0661068f08b4908701cec45150295d140c0508050b81d29186689cb4625817a860fc3ffd10e68b4a145e88ce464b219310c740c7a066381918f32c100111ac8fff454f8110056d286da46db236dd0db88dba434a034ac1a5c0d2f069901b040d980d4706b7035e81bbc2091435d01a600ac4abcf15f28af51080c04340435811c80e1c08da02370382d0e08a93b556b0400446b228bd101c088f0224039781cce0e4e4725a38f913ce08ca55eb22b995594aa8054b41cda0f2007c215e82adcc79bcaf243d74100511aea7af4e25a10800914118a578c8adf05732aa18517aaed0559c07bc55dfa279c13d6aa7a0802ab93441b814f0103e894a04bda12a009622475445d87898200a28bd16548fff427c0ae6c1ee40f761579a20dc103e894a04bda12a009620f06445d82339192c9b87431d029980cf82475453d0b3687ffa91845726853c0547a152514cc05bc490d2b914f732b7f8200210053dca863a06398203d3ccc8410032326d7118f404b20210019303ab827af0467a227c775c100111ac8c7303270203d3ccc8646463d01930119c88cf445d209d820022359145e8b2a47ff03ffd14b40a5b02970ad4c3d24100111ac8a2f459523ff81ffeaa97469701a581ae60d7b06dd8acf514b40a5b029701c041c8c078a03d081e911e6eab3e427c02b98151e8cd6466ba33690c740c77031f019380ce00c9a04672233d116e27af03c0222e811cc8873524f2ace1eaf07ae55788393856620e0b07b7028bd565c84f804f3827ac55f076ce15be0ae6152d07bc8200a1e4055f48837040fa2528105c097b503a212c40ba805ae42f40ac3d1ee40f7649550ffe03e901f500f0c88bb0467232591936863a063f819f00d180d170a62051cc30243ff81ffeaaf803ea03ead0f0c8be605f3822ec1efc8ef74467214c808a20c96464ba18e818ee0cea067702b1c569cabcc3a0aaace0f790fff421c021c810e6a0ae1ee40f76554907c603e22acd8200228bd1ffe888b451d0aba1559e58b2080088d647ffa58182c3e2ad8431d031cc0c9c080f44732299c11360aae4467a5170338423591ffc0fff464b0337c19e608cf4557a11f82c2422e9039c6dc5528c1001080288d64517aaa8d09f00ae60dd10aac8119c8448155a8aab10f200837029e022ec103e894a04bda12c41e14244d123085498200223590868221e192c8c9a431d018f80cf80cda372308d6430421e405548857c02bf0236c11bc93264b6292f25542aaa03a0b2a5a1f1f070803e11b71877f26e203c4c162024442ca9190c067c0aa6883e86e50a9a1176e096602f0246b117540997441505184304a1ab91abe8694069701ad80db40ddb06e52a7a828c2182544308d2e06b7837281bbc2a71435721a500db42a6845db825980bc08baa082fa882918668a2a4665040144bf225fd2bf084b204a5036e9103e8d320d310d6b06c3037281bbc887a145e84f4027b039d937101cea08008c73033e0203d298871120bfc2a4e15288a9555324a8ce1ffc0e865294a34b9295c231c54667416237e178208028b2b4de1a970c1a5c0c0e46b5836181b940dde10d20a8d80b4486da46dd21a501a6406ae034c04cdc12fc897f42590252840fc1825176e0bf643310a2f4f6a0a6b9084c2a2a1516212403a041d010ea8a89e1ffe8abf02b00f5a83d72a6dc1ca607b6446b22cad1ffe87c2038403cfc0f8807c603c80a4991216046c14eea8f3537a00ef354f60a81d087008720e762a0ad1a5c0837116a26d71166e094a40e904004200a58b119148c8b431d031dc18e60c8603208a7c8101e8837022e020f936b884a804a5020a812f691f039d90fff42080299c113e0414424d1d43829e015103d7c8d2e034b034dc1abe0dd7116a2303d181c85f105fb098d84614903608008b2a47ffa918447b0a4354de803bcd53988a76029e016c448e0080f44390227c289058b216548fff4547a299c14cc29bf1169210e050568552022e091d50b6487ea08008c8a4323218e818f40c73032605538407c28bd13ce09eb5367283611ad07844dc40ef38517a1410089c829a44308d2e06a9035ac1ade0d8606d581b600dc00dca06ef037a8434805184304a96f03c488a57450b830cd0bb80b1702f0218c5132e233844bfa6e5836d48b3d4b043ffd52c00e72421d02359145e8b2a430423ffd1cf40e7e474583a1c1ce489b702232540036e40c8a4645a191926b0863a063b831e80ba405d10327019680ce4068c06530195819740cf2060fa2cd911cc84c105af0847814ee0a0b026322519441a946c069724cb820908ff828c218250880252b469701a801acc0d6f06c3036ac1bbc25bc02610295d5296861002ee08c752398a36d0259043e8304a30cd45b4062210708c0f8200228bd1ffe89b702632263d08240b9f047fa1604154c83ae19148c8b4323218e818ee0c7a0339033d80ce0066c1497883f51bec2ca91ffe8a66055727148168e1b9c42b8854a823f0556820022359145ea8d50b0301ed90f8807c60f5f234b81abe0dd70607a17a051da0446451d0a41011cc864e464fa18e818f40661066b018f04798880f521aa6f4017cc0ef3503a2227d0be4100151ee080f4639a58480c740f7a433086f4017cc0ef3503a211390be43ffd08200a67044d86d710964097b4eae0126843343bce080088d647ffa322919168646431d031dc18f40c730327033a80c820cee03360203d11cc99a105338226c1ef4841445f30126903a41001106e04020dae2252811ac88d74517a2ca90c108fff43db21f100f8c15b11443218e819140cab0330833581a3e088b5169266600a440a3a043983de911cc9bd0064f2327d0ca28ef3463b831e818fe0c870673033dc197e0cfb068f08e2141f8855202aa02a9c151ea88d041f212a00b64097b459b21ab91abe8b4602d201a501a5c1c62061f8353c0da820ca52de0307d375a8c4b0246211b8595222ec08c809bf0273227290b48128a11ac8a2f459523ffd0c9c0cbe11042239910e622d24645a191918ee0c7a0653019580cc406860326019b033300f7a4de803bcd0a08044e0465223fd11760b0702a8026fc0a9084e642d21bb8833601a080b8215221ffe87ae42b003cfc0f6c87c650b10561116aa5ce838402359145e860847ffaa0e80ecc89b70445a32291916863a063b819380ce4068c06530239914161f920aba8822d26b08b5e053b817481ef4a2d4460fa34b9106c3ffd08741d9a166c8a66267f1280111705610f5d05184304a1420142e07784619a1138162e87660ae22b4e08008a2f47ff0203d2c0c8c73463b218f118f6890b048f018e818ee0c7a031f03228191e0c9606558198419ac0cef068f81950195e066406730346c0cc0088b426d026d809b80522028d028e8147c0f8e140189fb47c3c235d0a308b2b4304a2e6c173c0c2f030c01c400e620fb24769a2e48425e8dc7437221a501a560d4f06b5011f1142c55864f9227b8456f81e800a30a7e442940146113ee5b1e4f960f36077521f441cdc0716076b29f444f5a147e0f0321ef11a5c0d7306bd86f0c1ed4a69453d908ce82c80555d1aa496e14697036dca3f47bbd0b209d5e080285184595a1260126406fa038d03a781d5e0e93475f21d21172404fc09a5825ed23e0781a0f4027b30f6d0518424a06c1873f49e647c7c22dc117407894dc401381062c235d0a3086da46dba1a501a5c0d56035a01bc41aa4105f4e7e211f11754050c02c3026f9133c890a50bf0c4a828c29d3009f8275713c982e493c841c302e1485414e57072a046ba18250880277544ff814000a04070003b123b5d20de86c14361236190d280d2b069701ad81ad40d3706af8886120aa25ce0cd204c584334100511ae8b2b53b3a21bc1bf48df74c56a824523360d2e06db8375c4ec6303a20628d2e034b09d8076fc98d82a4818830b4508d64826897384df8267953ac224384da29b964cce233a0a308a4b05270249c09281b00139701d081bde0e2f0c3d0e7382b081c253a4414613ff6182611ae85184304a9cac4e0489ff02800140811d60762476ba2e4809f8272e0837a1b050d848d86434a034ac1a5c0d3e035b034ec1ad40d5f33610518424a06c0039e4235d0a308609472d011d80c2407714767a3d7d172404fc138d0940514960a4e024a06c003a1436b91b5e86d846d921a501a560d2e069781ad80db40dbf069b8357c1bae20a4110c2372c181c8742521b878a80f7c8f0b42b8a6b1828c29b104d6e84fc05c903b7d080288d7422009ba5112c089702048205c1c6e843e469f234fd0d280d2b034d01a900d5c0db604691b52846b29b744d2c890e1362a22e80f5c876644df894b94d6c8a77400306085368812210b120c1f430d01eb90ecca2cf03a022329113499361654a6c54232022e80f08876644df86e201de684e644e5216a0251499d43b34146114960a4e02940249c09281b0002c7039c91c5e155745c906360d4749ad476fc9a4c7ffc14614d240b92027e26b0845d08ce934b21ca84cf02679445d0233d113426a146970357c1b6e0dd7060721d993c541e1211ae85184304a35481aae0dde132528c7408f88b1a10490c33846701eb94b4094ba37242a3e0a308b92027e0999d0e542678133ca22e808c809bf04ad81d993c0c8d2e06af836dc1bae0c0f4607217a03c5404e603c1212840ae279c64cea39ca4a568d2e118ea3188f03234b9267c18250d488d4b46a721a501a5c0d3206ed81b601b94231d06ed23198304212210b100589060fa18680e54264a46970357c1b6e0dd71295830390bec07664f1501d011ffc08ca444d099340f048ae744eda11444df415c4115c84e24c93231d42371e0646970357c0d8c06ce0368836dc1b9e0dd306eb8303d181c85e80f15098a84c6c05e045db817705fdc18251b8e86e446e5a1a501a560d2f06ed836981b0e0db212ef8c3385cf81750187e8beb4cdb0160415942b6a11ae85184493043b10524371d0dc88694069586eb51ad405d4266325ff101f0a2f4595218211ffe8bb205af8307d166c85d0028302d2c26442ca916d405b00a9108ba11cd06ea437621a501a5e0d2703581b7f840fa4cdc12ce25fa18e6863c431d031e819140c9f09650563d00b428bd146604b80a0d9190830423ffd14ce054842a5297a9134c8bb202ad1e26846b24ba92aee1307020a211f8e0ec2ca912ec8977425511cd8e14888b828c218251ffe8a9f05158316c17ec0a5742c928b50142c2c3e0c1285f10c4222d4853b812c0246212ea1656869606af836dc1bae133704bfa25f9181e8b5a409b06940d4906ea437621a501a5e0d27036d01ac0de04146114540a2b46310fff454f811001aa40d9a036c03778158c969e08008fff466b219b10c740c7a063981918101e887245a508d7428c2958c304c1ff81ffc141212930fa7828c21ff81ffc259212be21c400e6207d647d321d111f64a12f424a015e90c2410050a308b2b4304a3ff80bcc0bce0715039ac1f54874643ee2302d0928057a03762838541b08d2f0210012c80d6025fa11ae85184304a1ff81ffc0fff454f811004abc0712073303cb81f340fa7474523ed90928057a082aa34b81aa40d9a036c03778158c05944593a705d14540a2b2029255a0717837bc4a6c933e49bc0401446ba14610c128ffe0220094e1112c08970479023cc08f4072e440b823b81cdc8494046921a911a968d4e434a034b81a640d3e06ed81b601b940dda021f0303d463a2316186707091295a34b81aa40d8606cd036ac0db00dca06ef252282a52152514ee7b660d2c24cc44310d9a06e503779276c14611ffc0c7206378fab926f81d011f1e84004517a14611ffea4ed424a041bc4a02250e45338203d18e6863a06450222d3ccc09b70ecd0518459522a3d0b6224fd4f5f017d80ecc8c0e4fdaa8385140c105645b508d74304a2bf815fe164a145e851847c307af80ecc89b70fdaa83d411168a0605190322914ae863a0513076943c2418251ffc0fff454f811000f280f9202b1082440bc48bc645db8177025d662e249aa8f8f42bd1d0587ff093601f568aee0f830ffe02bc015e87bf43ff81d0c873c03a103a392aae7bbe0d2c221843a024114200c3a3945a839fe15cc1ba21262870c1227c3ffd19ac8cd7431d031dc200c867004390299c2ab492e90b78826208008b2a47ffa15290a928a6710442203d16d40c73431e218e818f40688068d851cc603c100516548837040fa10582358a074425882d181e0c88bb04672325919348c9b431d018f818fe067c0346033681a2e14c4059b251cc0a928b6a180f0a2f43262326d18f40c7f03230345c111685220c05040147ffa20dc0a78081f4547a1058235884a80258891d511760f0e03c406e8843f4855245a508ce441f232590c74321a137c276a145e8c73463da18e80c7c0c8a064b01980111688ce451d081ed110e89bf445d1606820023ffd19ac866c466d218e818f4063e0639819380c8c0c9a04672830911aca4391fff0a77029e20888dc8a7a302a4c100111ac8fff42de053114182067c467da19f90c740c7a063f8325819ac0c9f063f02339151e8a670407a117023fc8b4a181ea421181d0b2a47ffa8f341ef48532121606dc8485285b1151f0a2f44db828e8db6c2ca91ffea1c60445a2cd91916957045a399ab8200a2cad1ffe8a9f022008b5117cc0bb702dd081d10bc0841611ed8bab8517a13e013d609e707c7a3bcd2a881e12145ea402451f013e0438c1b720445a8f6119168c77067fa3ec8200228bd1ffea3ac44db828e847da8ae611ec233590cd88cda431d031e80c7c0c73032303268119c87664b2a20c291f52218859528e747ffc10051656844011e7a1d991f1e8c0f460728b5117cc0bb702dd081d10bc0841604c982199107e136216548fff42a4a152914ee053c053301f180f88798e479a1b6d1ef505711ef50400446b23ffd11cc864e464f2327d0c740c77063d0190019140ce6067b818f04718857103e301d991f1ea38807bd26f4045a8880f4b0303bcd16bc0a67044f886650940105216548fff50e306dc811168c8a4645a19190c740c77063d031cc19fe238c4573015c40f8c07c407c7a3de9181ea2d442f402f9816bc0bb7103a22cd90bc0849a053302e7c5a9c10011ffe854a4df21c3187ffa14f0440c8b4a10ac042c0e7d0b2b42b081789178c8a9b45db92b38200223591654843407130504d1694100511ae844011b8010f9103e848a46630401441f82118469c235d0a308fff454f8239c0914048c043d88c9846ae8694035201af80d8206d206d70234914ae85924587a8b3c1166286a080285184595a3ffd153e0d2706cd81b681bce081f4565018c546628d4a46a5a34ac1a5c06d006d3036fc1b0c06d806e50295d0b2485e04587a22c8467085aa05ab056e8595a3ffd153e05a245d5a16e809944732438610061ffe8a9f035201b481b5c06ea046921649181e8ad7161f0401435b235b90d280d2b0352034a811a699b711a50d6606b7836181b948b92462e30ce1b568b7a181e8b2b4304a17c00c42062002c9217810b188bb706d5216891a5636da0d6c8d6e435c21a501a560d2f06d70518c0dac78760c1286a4035f01ba811a48c0f44e78188850d4100511a4846a421008c6828c28bb014ae86c24362234ac1a64146306d98592846ba14610c128624028601649216411f20908164a0a3085dc051588b6d0bc091e014af058c42370c0f43110a5790f68518846ba846d122e16320ac2122746971f1e8595a36dcb86c28bd08888521110f0518482aa34b81aa40d6b06b7836181b5606d806e5037783c48a2b305150837c14aea21e45db825980bc084ca135f04260215010a04504226645bb8394d1584235d0a30a22d3c4907901148a8aa50af4070807c7a6dd10df41ff81f16a2a4469701e8110c435481b0c06d806e501c2011ac8a2f50df288390c7889b702908146818f42241464f83b1d11cc890b42f70a2f43ff03ff81ffe8a9f022003e9d1e94221b510c226dc1a5c076846cd01589048c100511ac8a2f428c22cad0ffc04980499837c81c64074e075ba55ed20a6a20e46af2357d0c7889b70695834b818f4074846b50327c11cc890b0e7f105f8517a88490a420522028d028f8449a9d054577015e80f200708072983de91f1ea1be4639a18f118fc863a063d031fc0d100d1b033f21ee87ff03e1d1ca60790097ca1e811234186860fc88611a5c0d52036c01c2011ac88d750df231d90c788c77063d01950193e08e64485811f1427a86a4435321a501a5e0d27036d221f82860a5785150245c09140a57508da7fd10994707211a6a0df035221a990d280d2f069381ac110ac2cad28fc21a40b450ffe070d0396d10741a581abe0db70200a2cad28fc57fe0f2007080729a20e82e90ab290eba1be862582eb82712846e0a308d8638790672067b20fc82a42154907e422a8166c8bd615a70a2f430422f4817ae0c1f4507932b90d408e6859521ff8166c8cfa463b8339819ee0d0b02ae22ae941f885890bb5057028f705dc051589b2846b22ca90ab88aba44871c3f82a42154455d42ca941ca211e166d158f43272327d0c740c7a0645018f0437c11120b24858111ff0c7350e8063c83582459423545288ac7c19f119f6863a063d03228193e158f111514c4433f2540118fe0c7e437d0fff4a80221cca9a4234d1056234a0c1087fe10dd8fff8200210a00854203e0bb40c1f455d21550154e0552061fa2ffc547c1001145e8b2a452d0296c0a5c0ec644db884a1123c158f464f231dc19cc0cf741f905184304a1750129605e042ee030cd142e0a5744d5919d8eaf89ce82151e038a4685e08595218211ffe8c8a4645a19190c740c77063d019f00d180cff034502cd9298804a005eb82d4d427e180624f841561ffe8428029e0299829887106113405e8024d09ce846ba146139d8905f423e2241817540480052ba178108d484d60353225f91a5e1ac208008b2a4595a18210c1287fe07ffa203d10b48c76431e231f918ee0c7a063f833981a160d1b033f02cd929880b4605eb818110c028a8a02fb02fbc0bb40c1f42af218680ba00588061fa16040b248dae434a01b681bb60de702d1230cd176e18c617de05d0183f08d74469a11a9116e04820244216202c9415848544353d1aa48694069701ab82af641561656860945cd817382f044944166c85d1131d088a46452322d0c740c770339033d80d180670081ca0fc85d7211083ce255288544235d0a30860946a901b601bbc05924619a1618218c8a2a08f908d647ff03ffd14ce0a7702a422a3d298805745080023990b12157a145e8fff4283017484c7c28bd1ffe8a0b2d790a77030423ff80ab88aba43150b1682e8849304c7428bd1ffe89b7021d0822d088c8a070645226f90c7432fa0db00dca02c9217810b1005d6156f0fff42e8824fc4c7415c0547c3769389c83620db48dba434a034c80d480698418112ba0b250401437521bb11bb486940697834c81a4e06b006a70207d10be410e0da08d2b1a9508d74304a11f120be8b0e3c3d05184258828984efc5af4407c14f104c410053b28104411a712bd3b4b08d7428c218251ffe8a9f1057a239c14540a57450b82c3c18668b17164d08d74304a417d08f8861002c30163059341eb915d63dea119e944913950401434b0357c1b6e10452bf1072645798e2f844d88e6820023ffd41109ba2385d20884dee94c4846ba182515fc0aff164d050c1215060946e5037780bc48bc642ee148d8517a2ca93eb23ffe08008b2a47ffa70e8166c8a6602a5233590cd8863a063d031cc0c8c6f563f468b770fde281c115be0eaa0f780f8f90278b2b8467221c824fe325a16548b2b43ff03ff8403a0fab43e8839b80e2c07d803d603edc1d7c07bc4f9183da9150c053c1026218e819140661034081705168c05a405a58272c1dfc84a40443a78191a5c0d5f06db9c5b84b305a2820022ca91ffe8c73032481938195c067c0407a2578166c84100439016901696203703c4a6e201dfc89cb48ca8887846b214613c189d6a04732242c2c5888ba0645a3a3918ee10554331034b813960d6b06c30372820be8efe450b82ea809480a5744cd226ac2f04796d0a820544054303e181d5420153a0b1606088d072a020022ca90c1087fe07ffa8005172c05cc0597017052bbe8f724340a31e80a78063a0338831cc243c2aba16549fc345a301690169607093fe10d6b06b7836181bbc1ff44292028acb00c14610c1289b24e228a5783d007f5914361fea4697056c4f5f410050a308b2b46af836dc20aa05a24afc22edc12cc097b44a506d71107e1bad434a01b041b8e0a5744cb85e08595a56c43d7c8d2e06af836dc1bae05a24607225980bf805f604bda12901de6878444e5a76950c741986165487fe02e0a1a050c74067c03e30b368fb027da93f641f6442a202a180ecc8a2f459527ea87ffc28bd16548fff456f87c350af41f964543026dc087404464323231e82bbe8b2e3ee50a2f4f7e87d813ed49f95456f87c350af41f9644db86dc80a949e623deb074836e11f644fc901f18fc3c28bd1654860847ffa2e5817340ed244db810e8131e944d11171f740517a2ca91ffe8b36433e219f90c740c7f063f07de9136e043a2a01040047ffa3b290a78080f44391bb98fb9076683108c338517a3ffd136e043a02e88111919149f5119170a2f459523ffd0fb00fb70fac8ed68f2a83aa83c7e1f4c3e3b0a2f459523ff81ffe87d203ea01da1136e043a0a8001119166c8c8a4645a17440c740c77032d032e80982706e080288d74517a2ca91ffe9f35440f01cc01cd40409040b823b80e4c8e3742b0826dc08741500059b25e80168c17d34c5c1cda8517a2ca91ffe9f2e470f81c503e2e37de08028b2b4f94a7c8d14bc6cf6145e8b2a47ffa1ec41ece1f170ec905610f8f234b80d2c0d9325ed1e2b0a310a2f459523ffd0fb00fb7076b226dc0874088b4a800322919168b36431d031dc0ba24d0e15be140e446387c201d7c795e2be20a2f47ff03ffd0ed087b044db810e815de04464b050f7e87ff0261c3cba8531075507bb915be1e5847ff03ffd0a641ef00ac90fab8e82a15e8b63c7b90e82c100116548fff4639819f0101e8a6b166d063a06451e668f6981f441cdc071603ec01eb01f6e07bc4f6c879543da83daa16548fff4533015080a78798e3c5c1462080288d745c907a603c7e1ec0440f0225808980409023a023b80e4c8561054ba364d2f400d2e06e517c28f4c87870f0b41001080285184595a18251aa40d6f06c3036ac0db00dca06ef037a83c0c1e2445150295d142e0c3342ee02c5c0bc085e242ea01328319011cc42d1212c81b7488874699032290d30063a040fa31cc85c4381cd9ec2ca91ffe8f8602990299c14cc05420f45a3d380f540b36479da14f0e1d41ca808008a2f459521ed90a78080f4e1d031cd18ec863a063b8322819560661065781990111684a204af014683ce28d2e0f332387c0e282cda1abe0db706eb8303d181c85e802fb078a8139609da0e818eeb8f0308878445a1468276470e859b43ffd0aec0af20753a14c83a9478043caa0eaa07ff0794d2be23e1e1ffc16c71f570b9205c98f6a8200a235d1ffc1e3f0f1ca2078112c044c039721024102e0474047701c991cdc85610bd005f4d2f84927c1baf0ffe07a383e491ebe87d142b0970a8200a2cad3a0a9e32452f0381c367a1eb20a309e1c0f0b03da90ac21bc3469701b60f0842cad096205fc0afa097b8e290c1f831d0cdf846ba182508f89cec482fa241c0c20058c0b2504014204020581c14871642b0983483d7214610ac21bc34dda834b8164e85944818a28a8e0bc1821198e0d0e0277213b118a62fca0870160644859cec8595270ac59b428bd0a821dc2450d8146836e4054a456f83e181d5407b6429e06fdc1f1e8b920445a1ca80f4007093bd905d005838ab282002235911ae851847ff03ffd19148c8b4323218e818ee0c7a0639819380cc40cf20407a104010e41dce4463841550ae88d2e0e89035481b0c08e6452ba242cdc9c2ca936b884b20b1501f100f8c0ef343a022cd90940089f1395089f08291da7456f8152919ac866c466d218e818f4063e06398334c0c8c0c9a0ed5076c07c7c3ff80f0c9b881def0400453f220ec119c1d0542bd07408200214f02d7c203e1f0c07c63b470cae06639b898e87a18e818e6064903270329c195c0cc7033e034380d1807a007550764d17243e3e10b6234e0e541d900f6d062c183f0400446b2235d16548b2b47ffa14f0101e895e0208021c83aac88b70eac01c580fb01d52459b22d183ad408e64485822e81d1c90554697035481b941cec482fa11f11754048002f022349176e06a4491305a2846b211b008bc88c7044d86d7109641d5c077f21280139484144663218f8321414610948162a45151d438e9a01c24ea94749d0ce08c77064596be845f222fd118e090b0b162750d19168646424d031dc18f4064103360105108c8152a0a309b5c4259025ed1abc8d5f4695834b81ad40d8606e50417d17540a170e7211868595218210c129b8a44ed23068189605f6059b23039168c06ea499b1cda846b2746c11cc9d120dde03ff80c98066c0679015290ae8889b11950b2a430423ffd09108589055987148155c8b96183f0fff458302298d91c32280cc20cd6066f833cc19fc0d07068f815292b6274021ffc3e1e17241ef237101bd01e0f058415570eaa03951cfd850b91868e710f8f846ba14610870160644858417d08f88baa050b81618133c890a424d01290113409ca1dfd051846b5836181b94105f45d50285c099c85e044d58a5785c901e800f8806084e472312c0c141cd1110f0b2b43752375d0d280d2e036d037280b448bb70bc104004517a2ca916568fff4439021cc2c0c880f463b231f918ee0c7f032501950195e066403350343c0d24067e04af029f911168b3642c481488168c04884e55227690bec0c0e437521a500db406de02d122edce2b42cad0c128ffe07ffa2fcc117c862c42b8817580ab405840555a2e7c374e05e046e3a37290d280d2e036d0376c1bae05a24619a3039181e85fc02f90eeb8200228bd1654860843ff03ff81ffe9bde0407a31d90c788c7e463b831e818fe066a06730342c1a36067e053f2176811168c1f459b214880c340b4602e80221d2c0c890b0e2c8303d0bd00b53461fa12680b020aa7055da162038c405921f0f0b2b46d721b610d280d2e036d0357c0b44896612f70dd7469701c2482fc25985bb43ffd0b040bda187f060847ffa2ab91876155a1a64085b06a708d3828c2182509620a26052ba26cd142e679a1ffe887205338221d20c215220b6820fa0cac0662376f0a574515105f820023ffd0cf8867e431d031fc19ac0c7e02a52299c407c10011ffe94c4433f231fcdeb419f10c746ee61ffe8c8b43232547918ee0c7a0533819c01964054844bba29dc918c2b38455c17702f043ffd0874263e3820235e0c604052218c8b17241f05184e0025511144e127d1baf10554828234b80db005944e010b27846ba489d0b9010ea069701651164e9031448d02c5c863418252a888dd7469701b601b94059448f78b278a0f9481820023ffd0cf8867e431d031fc19140c7e243b04004445a32290c8c863a063d032ec0c9804d1441d08ce85d30aab8200219300cd808ce441d854985b50a7e8dea0fff820023ffd0cf8867e431d031fc19140c7e0407a21c8443c2ca90b6405b013b505184284012900be81b880607a1ba91bac86940695835c81aee04e113a5069606af836dc266e57e21b5c9b7a1b650b4e08290c7a03230887863b9b9c8645088782f7012884e5c26d8268c36c930e610c046978372cc41c2ca90abc85b424190b2b435b01b680b448bb704b309b3859521ff8174c85a605a709cb8645219190c740c7a033e019b0dc8c3ff81ffe8670033d016102ab42f7c30241a50357410e85d344ac08604285823e415482ae42ca91ffe94c402a4a152914ee46ba14ee2cda17e4095e13b51b6f0a310c96464d218e80c7c067c066d053102a5417b027344cdc4bfc35492dc28d2e06db9024834a034bc0db40ddb06e584090b6c431f924365312289419b215be0f3f2d8f04b10513162a87ffa14c82c140edf43b326d982d7a6d860a7816780ccc223392380336a0800880f4b32831cd25e2233a08028440040fa349d0d308694069901a680d5c0dba043315f8820023ffd2b2485320ad7a21c810e6153e0445a203d0c8c853c063d019b0ccc43ffd0a6415af4439855c0445c13f028c418250f38954a02e402a5d1b248d93434a034b81bb606d806e5040c5164e859445e322c5c942c3ffd157e3cee16548fff42b8814c83342854a42d20bde847fa329918ee0c8b110f08d7428c218251a9e0ddb023e21458619c30cd0ddc8d2b06d5058c8473222e8465414610c1286ea46eba1a501a5c0ddb06c310d28607a31291bac8d2b0de505184525829380a50092703d0023591656860847ffa2a7c35488af702be02be815f6057e070b81cb01d560f2603d083e4c1f36155746a7a35491aa686940697034bc1b140dc70367036dc1b2e0a9e03f126b1515e4057602c802c6c163c0f5e42b203ded1f9487e442b003f1d0a640ffa07e323fd81fe607f803fb01fd00fe40fdf03f0a29c917160b56178d0fff4d5f83b3935708abe02b016f68d5da2e1830f2858e31b10b2b42d122e2cd47428bd16548b2b47ffa26dc0874044646452322d0c740c77033e019c0155e8b9f02e882cd916bc05a245c59a408c3122af80b200561058f82e48d4cc10051ffe8a9f056da52002b6463e0321a99a54d4386a28351a1a9103c89a8e843381bd81be669f235042cae1c2c0e5703ab1a7c8447037ac1c6669f216568e06039203c5c0f44155746a9234b81b6e05a242ea1a3f83c8868740e120b2b4d3521ab91abc8694069581ac80db40d3b06b5016890ba818e144c32267cd0dc100511ae8b2b4304a69040b4486da46dba1a501a5c06a106c50367c0dd40d520607a68790bd0072a0aaba16001f3c19b60445a322919168646431d031dc18f40c730675033b80cd819a103df217d015b4845a4415820c84bfc1750d194555d0c128d4f435521a501a640dc7037501bc00bc08c0f4607231680be030ce0802860944a5825ed12fe84210ceea1a500d6406e10d0da267c130c19a7469581b901bac05e04607231685dd43dbcb71428bd136c0401446ba2cad0c1299cc42ea067f50d5c8d5e46afa1ac10d280d2b0697034bc1a9e0ddb06b5037280dd805e04607a303916b405f0062d0267918668436072d19de8200a235d33d20c0f4375237591bae86940695834b80d640d6a06e50178133da8436266319a744c3226a8129625ee16568b5a0ceb99e582ee0c338200a25fd12f684210ceea1a501a9e66e21f0c555e08028440034d01ad010cc882a26630401446ba1100086c0408040b0267912fe8d6a4433234ac69b4100511ae8b2b42d121b691b6c8db7434a034ac1a5c06b406b703548337084360437021bc1bf489b245dd84ce87c318c98415881f8200a3ffd153e0a73420d020b84bfc110031c299a405dd810f84d9431dc10e60b0603380ab2869d835a8c70c1e44ccfc100509641865135d04004ccf0fff87c3199582b8814c833308ac7029e0558c569c3ffd0ae20532151f0b2b4cb1830390dd48dd6437621a501a560d2f06a781b681bb606f2034e01ac00b4498c94200a28bd165686084304a3ffd08800dff070f81c500810081606fba650010cc09b7021d0111919148c8b44bfa18e818ee049a05ad025380d180cba062501bf918668a07062593b68517a2cad0c128fff4ca701689317006da46dba1a501a5c0dc70375035481bbc05e04607a3168186685f102f919268c9ba1a501a9e0ddb0c9d8303d1bac8dd74695834b80de40dca0c9ea632508028408040b18c38304a3128c7cc2f9c17cc191c038495578517a2cad0c128fff46e381ba8181e85aa05f382f980be005e0462d030cd0de08d320355064702aae8867037b037cc1bfe0e0606fba1bf93224383e145e8fff4447037ac1c6607210392038dd0e3c8e5244db810e813d60a0702b8986c8595a18251e360f5f0c6d2353d1aa486aa434a034b81a640dc70375036dc0de00c0f4607216890b5405f00c4e85e083c883e180e120b2b4304a639116de0bf603950555d1a9e86aa434a034c81b8e06ea037801781181e862018670c0e437521a50c65410051ffe8a9f0220013391334882f10ef0726070515578595a353d0d5086aa434a034ac1a640dc7037501bd00de00c0e4c6402dbc2f04353c0e54555e0c128bbb05d5030cd17ec18c6165684400c5c22d5c0b540c0f4376234bc0d3806b0306b1874145f0b2b4304a3ffd153e05a2436d21a501b7c06ea05d5a1880607c2cad0c1298920c4e054900bc48bc642d122ea80db48db7434a034b80dd40dde060723168619c2cad1b8e86e4434a034ac0db40d6a02d12133116ae133a0c12988346e3a1b911b9486940695834b81bb60d6a06eb81339181c8baa05fb0c338595a18250bc48bc645db02dbc17540c0e4b8a8c338b7415578aaba353d0d280dc7037516ed84f7186b8595a1b611b648d2e06978375c1b9661922c14111a1ffe843a0992a5400a9541b912478266a107e25fa181e85aa178d0f860595a615917160b8602d1236dd1a5c0d52039501c240f22555e0f220b2b439501c242aae8d4f4c2421a501b8e06ea02f122ed816de144718170b2b4304a353d0d508d524b7081a501a560d2e06e381ba80dc40db702f122f19177485a242d503168605c21984bfc2359145e8b2b4304a3ff81ffe8a9f038322afc2ffc8b370bc501789178c8bb602dc02dc816de0bb705cf830391bf486ea46eb21bb1136c06940695834bc111686da06ed8362c0d6006ca0645a5b5018668a97463b837dd0c34097b4298814e919740670033d010e809340acb05592132111fc1612145e8b2b4304a3ff81ffe97d343752375d0dd886940697034bc0db40ddb06e501ac00d9405a24b6a01789178c8ba705ab02d5c1bee85d60b66030cd152e89b7021d037e918960a760223225ed191484a8031d04b540ce40cf6058b055e8595a1825181e8c0e4be6017892f762f1a16568dc746e521a501a5c0d8e036d0364c0b4485ac22490b2b4304a1789178c97b80607a30390b540620062d133b8595a18251ffe8a9f0375237591bae86940695834b80db406e106ed81b401b4c06d802d125b30174e05aa05ab02ee90adc0c5e2def0b2b459b85e280bc48bc645db02dbc181c86ea46eb2375d0d280d2b069701b500db40ddb06df81b602da8058c09b505918595a18251ffe8a9f06e3a1b911b9486940695834b81bb60d8b06c98375c181e8c0e45fb02dcc18668a9742f8853a8595a1789178c8b6f0b9b25c506074100516568fff454f85c4c0bc48bc64b9b21a500d5c06b406c9036f80dd40c0f42d502ead0b44931b06db236e91a560d32037101a601774881f499b812c84bf4100516568fff454f85c940bc48bc64b9b21a500d680d8a06c9036f80dd40c0f4607216a816de0bab42d124c6c1b6c853a069582a6d152e8d8f021105408595a349c0db413370b96016890b540b560607a5c9c54dc2cad0b700b6f054d230390d948d2f0dd90fff454f8371d0dc88dcb434a034ac1a5e06d406d3036c8161e058c0b230f1b039303828b7b4376d0d281baa16568dc746e521a501a5c06da06eb8168917cc303e16568f5f4a91217201b5c86d846d921a501a5c0d2f036d0375c1b960c0f460721789178c85aa05b785a2858785918aaba353d1aa4869406970371c0dd40db70a32018250bc48c0f460723168a23c2cad1aa496e1469702e2c170c4bb61c9e555e1a9e8d52435521a501a5c0d3206e3836dc0de005e24b660bc6894609b2858314618595a18252a4805a2490301789178c8bb6291b0b2b4304a1770176e132718670a2f4b05a26d8136e04dc0290828e8147c16b90e810fff4439162c85830229847fc142052bc1d501ffe87c60ac9257c50ac00857029904be51f1c07a0020022ca90ffc167603cd01cd81dd48ed64b0505a3c119c8c96464ba32690c740c77031f031cc19d40cee066d03418158e054a4547a16c40b8285a40569a11402b60203e080088d647ffa221d10e408730b4321170107656f6080085184b0fa203d11740c7343c4a18e813e404b10513032582c5415f9119f08d64b350fff846b214611ffe84fc072981d991dbe87900b05059390f6c9665422e014f0110e8a8f443995bc8200214611ffe961f445d058b10f088872025882898101e962a0639a3bcd0c740451064b08cf8200a20dc1176081f43c222528b1b41001165487fe046723259192e8c9a431d031dc0c7c0c730675033b819b40d06056381529151e85b102e0a169015a684500ad8880f8258897b8595218210ffc0fff42ab22ab90b040b9605a70ba687ffa2afc443c14610a1004a4052ba1b051b0c8694069701b681abe147e12f70400446b25848101e885202280233d192c8c97431d031dc0c9c0ca62bdf08d64639a18f10c740c7a03290327caf7c57a8af8c322d2ae08c77065315758200223591ffe8872043990128619a2ea8267425f912fe8966025901689129e207e08a23bfa1656897e44bfa25981296168a103e894a12ff0f8f457907ae8aba88e68653848883ff03d9915e43eda1ffe856003c8028bd1ffe959003a0212402bc085322b2507542bb707fe033601a080b82152a0f880400446b22ca92b80888f0224011281cce07364465a15d8192c8c97464d21ca10c740c77031f019f019dc0cda0569a1529151e85a402d88b3687ffa56bd10e456ee151e944c11cd04004445a32290c8c863a063d031cc0cd8080f4547a14f03db414f03de4100116548fff42232540019148c8b4323218e818ee0c7a06398336c0c820670033601529151e85b103e302cd9168e0b4b0557215390a78080f420a211401f1e85761ef508570e8108d64a7b8a2f86a7a35490d280d2e03570371c1b6e56120ba20946098d0b2b473d847dc0bc48bc644bfa25f916ae0b720b4504014595a1260126425ea1654945d0c110fff443982c18113c23fe110c8400446b232290c8c863a063d031cc0c9c064c047322339119e845c0228080f844f08cf87ffa10e0087404ce1da7064e06538239911741222083414ea157e222e11ae954b0a310ffe07ffa15210a9285320ae91538165505610f69045c119d0a7b166d0be60b4504922a4b0ffe03ce215847a5434b86c341689176e26ce0c128c0e4607a2fdc0bf81428283d08d64517a31cd2a6018f21ffc14040f710b3644a38255825d4498832742359145e867c467da18e818f40c8a064f84af8473454a523782caa145e9510448f05478445c249c23e4175017162f1a11ae8609457f02bfc2c8c10011ffe8c8a432324bf10c740c7a0533031cc1964066c02a42203d083c25da080088d6459523ffd257808e644bb2193924d8863a020f0255819ac486a0a64152a165491bc29eb08d64517a19f119f6863a063d03228193e0446448f0247c473428bd29e2891e048f94e88223232291916863a063b8336c0cf8067002a714e6846b2528847342ca9088c932506452322d0c8c863a063b831e818e60cdb032b01a1019640977486a04945260e0596128f0d2e20ab0a2f448f088a85c302e2c2d142359145e864e06538196819760d0a0473224780a20526a165485bc02df0b36846b228bd16548fff4a5102399123c12ca42880322919168c8e431d031dc0c7c0cbb066d819f00d180670033d0333c0a9c14730523a5285131405d10268a26990b682cda2564193a0c108ffe07ffa46dd155c8c3e029905848200218210ffc0fff421d04ca9098004d144d32256810740bb34315048885d50c338268a10e826044bc082ac2359145e860847ffa2c1c11fc0c1f42888a478a38840084198a7384df84e68595a2e380b88168a1654860843022301d17ac0bd3059b22fb860fc28bd2698182228a4897744bb224ec9b7431dc344c28bd1ffe8873028202c18114e23fe145e849026670b8b240d08d7496686098517a282c113c50b60ae44c3a0b98153a18ee325e11ae85184527014a00924092704e9211f1216635da1654941f09690b368a0f8470c97e44704645c4800327418e8645431e89934465064bc4708467c235d0a308609452981248124e0bc6423e218809624235d0a30860944ff814040eec8f36478fa27d80be809d24607a35dd1a56375a0a3089f304fb0eeb8467a23fd192e8c77194d045c107d0b2b46eda37790d280d2e0375036dc181e8be70b4510d6165505f218670a270230891b8517a2ca91ffe8a33028e012e012e41388134f131c166d051843ff031c80c703eda1ffc1409074321ec115ec3eae280c8af305790e8e839f215e87b543d690ffc05610f75044646452322d0c8c863a063b831e80c9c0cbb06698336c0ce4067c03460329819740cd2033801a40196408d64595218211ffe93de09eb215f00afc0aaf42e882cd916be04aa04b9a1310269428bd1654860845cb02e5c173409a64519098f846b228bd1654860847ffa4f11095413b4459b213f81464050602e882d2816fe0c1f455724e682a742359145e8b2a4304225cd16960b3645bd82d7c134e92d504ff028c82760239a099085d2183f0b2a47ffa12a812de4e72145e8b2a430423ffd12e68936049b8492d16be09a74269228dc0a2204c4060fa2c1c15648c3f447fa15a029b42cd90ba2132211ac8a2f459523ffd176409a742550254c12de0b3642e881321141608e642c4814f82af42ec860fc16202af413210bb005d1166d0a2f4595218211ffe84d144d3216d017640b36460fa2d28168e0ab2461b830f8523c2359145e8fff443984ca911cc8953028804d184a9880f82002214c109e203e0c128fff454f831185d5c11001a7e0d6e2681060946d70371c26600b2742f12317817748c334371234ac37742359145e8c8a4645a18e818ee064e032d032e811cc84c10505898f863312c0846ba14610a5004920493846b108f890b30d5d065a065d013044c7c10f84d74174455742cad152c0b5b12ff0c3342d1237791a5c36de25de10060d280baa06ed8c3382b901144467c252c4cf418251b5c0dc702ca231185e341448523c10011ffe887226270ba70b45064611170fff421d011190c8c8c7a0659025dd126e093625f912f719150401498b02a6d0834041809990401420b020a82664203d24c431ce12fe84be44f9096b82f601144119e8ad6464ba31dc677417a8300c10010c1087fe07ffa21c8104e093b049b12588595a2e3c1714168a16548c8a493a92f883ff0f8b859b218e833e4100515348a9744170217840fc18e864b434b86ef421780862207e1b6e168a1a5c364e174e30ce11ac8a2f47ffa4b7025940446448f823990c9c8650431d018f819be0cde25630fff46452322d0c740c77066d819c0958c28bd0a2011aa259504aa12ed0cb2495e231e80c8c4b2a0d5006ee20290d2b1b5f12be145f08d74304a2c2c1614047c4619a1aa91a641bc2173e2f1a18ce307e1164207e123c222e0c741a220cb09201250905861867060942f122f1920628c5e0623106585ab05a2831d126782a705568304a36b91b64869406978376c1b960c3345d38bc68517a18210c128dca06ef04a600bc285d6062f030cd0c340c1f45f783198143e18b2145e86084304a2e7c188c0c3346258307d18ce05ea05050c3f86971227835b235b90d280d2b06e3836d82048178a188c30ce11ac8a2f44732247c93044808645418e818e6203e1a5c40c61a5c372a11ae8609457f01c301e8e10ea0b2904004645219190c740c7a0639832c8101e895612ed0fff4327240850c7408720645044482232155919168c770ce1063a0645088b846b23ffd0cb08cb2431d031e80c9c064623ff0aae42ab230ec5d3414611ffc07d2424a0e87859523ffd166c854e05a702d48557423591654860847ffa10e8126e0b3645cb0173017340c1e0557a263d11fc239a0dc88d2b1ad508d64595218211ffe857c02bf03e4c166c8b4e05a90aab820022ca90c108fff4439024ec104e0b3645cb01730557443f8855c1a5036d41461137409bb1d7f051843c12289876dc2ea84cf421c8407c203d10e4111a18fe19fa166c8a660a9108d7428c2371d1b96869406978353c1b0e0db223bd08d746a9047f423e41ff80ce40d0a02ed055e831d019c82ae42cad0b900b8603ce05a28473218e8327418e866b4111910e6239a11ae851846c301b6014ae84840b290b2b42e202e38172605a243ce2215c73dc34b86afc431918bc178a11ae860948d3830cd08f88ddb46efa472d0d280d2f06e38359c178c84ca09850d2e0db10a5742ca2121023e410011654888b4645219190c740c7a0639819f01964097744bb2254c0954432612762cda0bb826be11ae8609458b81230186689ae4377234ac6b7424d84bbc4614326431dc65d418f864d41a506e3c34b81abe46b216f60b7f166d04de0a310bfa0c63095709a30fff4222232291916863a063b8336c0ce0054e155f0a66166d0bf7118d0518426f097b86452269d0c7432ee0c128d4f435521a501a640dae06e381bc0164e90260bc5051844dd91868304a1890188e059448040bc686978dcb8645a31dc331418e80cb40cbb026004d1846ba14610c128b17048d030cd14ae8ddb434a06c185d5099a863d0646846ba22dc122e43de0b702a6a11ae8b2b4304a454108f011550855a34b80db00dc606e503778164e8594458b830cd16140c4608ad84090177e8bba42dc02cdc22c80a9a489088d3869786a687ffa2a7c202e84300693a1a501b140d92029d0a97836d236e90d280d32035201a60854c235d21fc8917069701b60593c235d0c12911f487f234b81aa406d80370037281bbc0b2742ca22bfc08f8848202c3030cd18bc1135481221b691b748694069901a900d30101708d504014595a3ffd153e0bbf45d5a2cdc16ac1123480ba10801a4e8d2a434a034ac1b240d8f02a00a97823522a6d0d4c8d2f0d9508d74595a18251ffe8a9f0855a34b81aa406d80370037281bbc0b2742ca22bfc08f8848202c302349186686a44353231780d280d2f069381b680d941017081202a6d177e8b5617570401434b0352c1b260db7080b840908584235911ae8a2f46a901b6008f88b27447d0162011cc85100911047c46970d528595a36b90db08db2434a034b81a5e0d27036d0364c1b961017085b840900bc48bc6454da2a690b700b5621810b7a05bf0b3684bba43404bb430cd0c60295e08008b2a424e024e8101e8956166d09de09c30b36449d880f86298601828c218251b0c0dde052ba1890619c2cad1b5c8db2434a034bc0db40dcb085b85a28208080f8595a1825173605ce0bc306941a9f0d4f434a0dae854da2a6908d488330425881f834b0352c202e234e11ae85184595a18251ffe8a9f026f02e4c13ee04320836234b81aa40d86036c01b801b940dde0593a16510bc48bc6457f831180b9c0c5e0837830cd167e059c05d5a41fc08f88917048d0234d14ae86a644cb834bc0d6025fe11ae8fff454f812081616046a46a521a991a560d2f06c581ac00d94100e454da252829d4235d0a3090670c1304014595a364c20aa8a5e153709ff02800a57846ba182511de0f7718670646463d066c846ba14610c128d5206c30377808f88c33450b028ac52bc10050d2c41220800892a03a8080f8826a40c51a5c1a5a08028518426f040c51a5c0d4b06af8410d10b6085f103f040142352234d201c897e44190212840fc10011cde0e7a101f060847ffa2afc0aac8aae42ae230ec0b12307e11ae860946a901b601b940dde023e22c9d0b2885e242c303178619c27dc28c42cad170e05c60b45040043272327d0c740c7a032c018f012ee89764495880f8200a10b80860207e1866858608f908e64407a327d18f418f20a3089f712ff05184639017890b288dcb46978db282002235918e6064e0407a1e280f42239a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19994 24089 == pos 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19994 24089 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩⟩, ⟨(sz.scIncC 8 3 (by decide)), ⟨(sz.scIncC 8 4 (by decide)), (sz.scStep1C 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 9 4 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scCapC 16 (by decide)), (sz.scCapC 17 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 103 ||| pos 107)) (b7 : f 7 = false) (b8 : f 8 = true) (b43 : f 43 = false) (b84 : f 84 = true) (b103 : f 103 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [14, 17, 86, 169, 206, 214] := by
    by_contra hno
    have : (pos 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b43 b84 b103 b107
