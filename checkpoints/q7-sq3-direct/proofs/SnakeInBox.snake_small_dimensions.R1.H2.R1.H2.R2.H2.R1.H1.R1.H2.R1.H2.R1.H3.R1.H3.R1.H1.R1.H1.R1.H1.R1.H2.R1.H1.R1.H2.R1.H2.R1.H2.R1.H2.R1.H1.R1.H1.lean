import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719172731011) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 122108149311589196837830788)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283)))))) (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506840682651) (leaf 103914386186389))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 106113677910161) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 97318121824393) (.fork (leaf 128104984289447) (leaf 128104984289445))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 136902151184567) (leaf 136902151184553))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259986953)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 110514274869385) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849485) (leaf 130306960629901)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 131405666967751) (.fork (leaf 131405666967695) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (leaf 123709085524113)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327672045651)) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 1761367) (leaf 65427317907539))) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 1777753) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 136904298930391) (leaf 136903762043081)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 123710025179297) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 67627415068771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174052606756504830124) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562420147570182111414) (leaf 136905775554777))) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675))) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971)))) (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4342047) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4473225) (leaf 4538761)) (.fork (leaf 4489613) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4489633) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 4456927)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 123157516910646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 37850546188) (leaf 37984780302)) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38656098346)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39998783592))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5046837) (leaf 5128759)) (.fork (leaf 5128809) (.fork (leaf 5210681) (leaf 42820592185)))) (.fork (.fork (leaf 5292669) (.fork (leaf 43491762747) (leaf 5309055))) (.fork (leaf 43625996859) (.fork (leaf 5374599) (leaf 5390985))))) (.fork (.fork (.fork (leaf 5407371) (leaf 5456529)) (.fork (leaf 5472915) (.fork (leaf 5489301) (leaf 45505274433)))) (.fork (.fork (leaf 45639508545) (.fork (leaf 45773742657) (leaf 46310679107))) (.fork (leaf 5653161) (.fork (leaf 46444913219) (leaf 5669547)))))) (.fork (.fork (.fork (.fork (leaf 5735091) (leaf 5751477)) (.fork (leaf 5817021) (.fork (leaf 5833407) (leaf 5898951)))) (.fork (.fork (leaf 48458424905) (.fork (leaf 5915337) (leaf 48592659017))) (.fork (leaf 5980881) (.fork (leaf 5997267) (leaf 49263829579))))) (.fork (.fork (.fork (leaf 6013653) (leaf 49800766029)) (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 50606170703)))) (.fork (.fork (leaf 6103631) (.fork (leaf 6259443) (leaf 6341373))) (.fork (leaf 6349397) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa4a8ffe47ff953b912ce0e3e073d03b5c1dd68eef077b52c98243214951ffc8fff2a7121190122e0e37039e01d411d4c0eaba59304864292a18e91ffc8fff2a3721438143e0510072701ca00e8c0eda07a381e901eae07ac47ad81eb80f6007b102440122818f60c7e2a3983d39198e04f20292a3ff9a9268be705f5817d017dc137a450d81a910d4a8d4f43328333819ae0672033b01a780d4206b003500351c1acc0cd62a53242290eb8b7a308ed81ea93990e5e60800852547ff23ffc0b0010db2a3b81d71095c305f571ba11850a140a17062f018a070488b4609ff87aa87ff2267814360580180f81495a8f6908a43ae2367d0d7c0e0e02d1041906f4607aa49f3a34ad1a5e86650335019900cf01cc865cd5477149d2861851b11dfe167c40185c0a216843ae41568169c0cc7050d8e0122bd414951ffe52f8459f151750e3c0e3f073d83b780eec8778077b81df0a508852c05a7101323d641005121c852547ff23ffca84c8412021f024a81cae0e67473581cd80e7045ff45a70396da5ce0beb02fa04de90d4886a543532353d168c06650667019a019ae0e3a4398219b00cec0cff069581a780d6c0cdb033f01a080d400d4706b3033d81ad40cd61b432478081f612f508ed829380a520a17a1c90401448723ffca81284140234811a8124c0927071b01d240ea28ea703aa01d581d5c0b4e0292a3ff91d2e8b46073b21d39a63a852545f39444126f4852c6d0d052547ff350110fa404f2a3c9052547ff23ffca7fa87ba47bd03dfe964c14950b888ffe47ff94c34a7d885ce061f01ec81f56d0da44ef813c009e2079169a802d383e2c3ffca6bc07d403eb039981eb407b907ff82678a6f00f86450d8a7840a4a8ffe47ff82d1c17f40f9a43b1213c8095c4dc6661b94f1914ec0a67029b132e1a726852547ff81388a7900f3f428553c78265489a87ffd380831d231d91ffe5392442d87c091aec86bc46bda35f91aee0d7a035f035fc0dd00dbf03720367c0db80e2a06e307ed0a72a0f1e518712564420a867643328359ca73a0a77451b028fc148c0f3f4324a23bc85fa4e8d4325282d87ff814c41e5e89ee217e83cfd09943a2d92c1052542710e53a63941495a6fc538c4271131c9142eccae0a4a8fff078f285250d7c06ea118614e0814ee851466030fff051f83cfd85fa3cbe3f68ca9a071521af86e1c29d198e5052547ff23ffc0ab40a1b29b00e12c1e3c84f026e324de90d4886a646a7a19940cd00cd7033b033d819ac0fff03b12478023b6d39213be52e49b8d052547ff34b680a4a8ffe69a7a393c1cde50da44ef813c009e207224dc021569be5c14951ffcd34b47b352c98292a3ff9a620855a066382d18a67a0765076314369a5ce09df02780286df93414950b88863a47ff226781436532d45ff02ffc0c00060107d702e380b944fad427850168292a3ff9a638532227a331eb113be04f009bd2e12c6d0c3c6e0a4a8ffe47cfada1826f404f29b8d052542e2a31d90a580a5a286d33719188c0c47031203e7d28a8a902233050da45a707c682e2a3ffc174c0bfb073503ddc1f5e0faa4292a3ff909e44dc64763a12b8a5fa0b4e0f890ffe49bd21600a42eaa1f54e752d22979a3ddc1f5e52bc1d8f52ef476f03bdca5781d62a5d6874903ab14af073b43ffca5bc0fab03dcd2e58292b4aec7ff54af0ff7c3ff90ab4058009c60a72513cedf2e0a4a8ffe696a14b650f7d4b26a5ac8c3e295e07658292b4b247ff41ce0a59038ea0a4a8ffe47ff810f81c6c071e0733239a81cde04f2a1b5052547ff23ffca5788e5703a483b781ede07b947bb81ef809e5409214374ae609e20bee9b8d119802e2218e91ffe5284295514aad17f60bfe05ff818000c020e6b0753d254a954cdc683e951e487ff94a99a5461d461ffe52a247d52331e941c31d91ffc8fff2941a331c0cc4066003eb0399c1eb407ba0324a38a90d7c0d7b2943a4de90d4c8d4f43340335c19ec0cd608f00476c461c0580a3450fff22ce27c087c341de202e41005121c852547ff23ffca45e8afa292fa105008d2046a046b02498124e0751475381d501d5c4dc645f3830d8a2200e9762bd2216c095c0aff074d3279c0e9ca2f5261301d0190140e87617e874282e2218e91ffe523228f21493917fc0bff0300018041cd60f5e03de03eb8171c05ca280b07d48200a24391ffc8fff26e334905104e04940733a1ce4848eccfa05f7518687ff23ffca47607d603dd016028f4c171518ecd0da46230311c191c51cd47ff22bf952c43ff90e6c058093cd052542e2a31d91ffe51ec45d302e9c17f6060206030301c191e0648039b01d500ba20faa66601371917ce04ae290b01f1166b608b68c03052542ad14849142e1e667be80b0628fc947c110b61f02443d035d91af68d77035f01bb01bbc0701038802e1d170c8639431c347e90b381fe4056322c9854f547c43e7410050a724181435f035ec0db206f00f81298aa8f79164599347c0972f422bf0f9551e40292a12ba8efc14951ffe0f8662d02142a8c043ffc0e640e9f03e823e9e86d43ffca3b2872c03a501ee91eff412618ec8fff28e4a32380e720eae07d701f592e028712435f1473093b61f1a534a0f9742c12abe8200a24391ffc8fff28c6a1568a35e4dc649c682f9c17dc23e128dc211a408d409262888075187ff946cc1cce0f5a1be4a9c984873412509283de2848f05c4431d23ffc17fc0bff0300018041cd60ea707af02e380b9450130fa9040042433371926f4a9a51bea04e340d4886a5435321994199c06680337019c80cec0671067b0118108c2c0a159b30fff28bb14610a30c502403ea116807c3439ac8b40396e0a4a850c0285145e81ffe0e6707ad116711e7eb32c1f0d090e6824a12508ba0396e0802890e47ff811a408d408d60249024980ea28ea7040d03a5d9b8cc2b022bd22f9c10b643a10292b309876540740640502c181d0ed13a074d344f4941224344332819900ce0068106b38cd9119dc8cef5d93033380cd00d27069f035b819ce49e70230305600e9c889e16c7905047d36949543128147041a2918e0cf286652504a434a89b1447048689325a22504864292a19910ccc8ccf4334a1994199c06680335019c80cec0690033881a080d1c0cf6068b8118154cc29f656c7825180a38154e5129a93e82d001d39434c86fc46fd235dc1af40710038301c50dee490a069c61d0a0a4a8ffe45f5817d017dc137a435221a950d4c8d4f46638286c0cca0cce03340335c0cd80676067f834ac0d3c06b6066d819f80d0406a006a38359819ec0d6a066b04bd41cec91db08f01438d167c0b46207d8d38c0e9cb8324527014a40b013cd61ffc85800292aa69426440740640503a1d0a14d51ea1828731074f01dd01ede07b803e883e989b8cccba49bd21a910d4c8d4f4332819a019ae0676067b033580ec291db08f00168869c63cba0a4ad0ae471d839dc0ed8076e077701de869ba0edf4757a286c198e0b4e25d8315e90a141f0251a00ed682e2218e9a09285ce061f818800c420622063f839b81d5407b207bf02e3c0c78504d03e2a331c0ec8899e050d941ed15f4507f42d09423410de052542570f77d465c8a17282f18aa829c8422916fc3b4843672367d210e885b06bb81af80e200e0e08320b40831c43e79168c313b63383b228292a3ff9116c05800437812b85a76d06a48452367d0d7c0e0e02d10b4b420c8505e1bd18f9ea83383e79168cf77e0a4a85a1282f2285c486886650332019e448507232a0b28ce7682b819a01a5c8cd208c28446283f067246732339d0cca0cce0334019901a7e068006973add82ad02d38133c42450ec904004243340910812087f0727839580e684dc6630b83969a0560cc705a7115e910b60525450d87c095c62071c51a00397d221e84ae0392a168019ce850a0477b9cf87ff22be8186c0cc705a7113151436efc20b88863a67d222e6c17fc0bff0300018040ea40f5e03de02e380b940ec6680983e1d169d091a1ffc855a066393f250964500a457d02bf85c4a1f261ffc899e050d902b19f5a89ea059f02d181f36cfdf08ed93fe018748d5a50cda19940d020688464b052542940296c14be36860ca1219d919dc8665066705239245c8d3705470227869c08b070e772b8942c8c87c946bb22b6d1aee08872c2b0525433221999199e86650667019a00cec0d5a034101a2419ec14515192847800a50210544e7b32e511de0906446f87988292a3ff90b0004ae04378286c9f5a932209ca2b7e017ce1451452d8d38109e84fb448452de8c705a0f9b50a04fac980d0ea5148688b46033283e6d0cc93eb28324ea560a4aadf80a28a296c65ccc9590677a4588861c243918ec8ffe67be214440a24074503d281e989b8c8be7075d33df526f486a443532353d14360cc70332819a019ae0672033b033d819ac11e008ed93e180b013dfe0964415a44f502cf814eec0f919aa079c94cd0b9b2300d2f887a7c3ff99da4855a278013dc01d764dc645f70286c0ebc198009c6c6038200217111ffccf46429e029e814f60a7e0202020380b900b97270222f9c17dc0cc7050d93d7410df3d5e167c0aba02d0913490f6cbb2269c305254d28012b8157c86964697233380cd00d3e0673811853eac143c459502d187644312489a54dc649bd21a910d4c8d4f4332819a019ae0672067b033589e0e8ffe445b118050b00299a26490400424333c9c333ecf1d046f0236c131c0816448d22a98157c884f458b942282002120011dc133e440b225dc151c0837455f22cb8fab41001090c999f446f0236c102c891a422a02a980c748ffe5425025390c848c5e02da059b9162e058a02c602af90c32327a1ffc88b62300a16005334138d1ef6cce88200212191ffc840a023281198119e074826e322f9c26f48bee066381a910d4a86a64332833380cd00a1b033b01a780d400d6a039d33b7c845ac0ac057d021bc2f20b82d5d913deb831d22cf8168c199f474da2adc0ab80b1b42cd21661163c8656064b9040a766a1d201d2c899e05a745d0a765a14f22e9d386117ce4e2007b3909f9167c12fc450d81495133c4e9744ab0299c0a72108a44af836791b3ecc3706bd01af80dc806e205a301f059d488a4e24ac8cbc49d528a37261e8650991183cae0f18a3175a1501e7911df3a7a0a4ace9d03cf2142811de472120a08f2b8292a8bf968540f2b43c62285e714414959d288a5f986f0cc705a301f059c484e7a03cf223be744c6509466086765d9009eb8292b39ed149e0a5608f0219e50cf48665066701a300d1c4105185fb0418795d326c795c27e89c584e5e271683cad11be4e5f6737a508592b232f1987b49591978930f4239e878c4332213280cca04d9433b036bd120c8d77047381b841b8ed23e4281396e10b621400795a1001090c852542e2218e911be4e3542930293c3284a3c4033b233b90cca0cce033c81a281a7e0cfa068d059f053da33a044fb2c2fd189c0bce05e781909147c0658048d22cd9165e88ee02c482059105e12720a4ace2d118f050800a6085141a56938a03c6412b8292c28d8147e078c4795a1495095c49591978c8888292a285c0a14142072990cc705a7115e93e048d7b435f0367c211506e6080085c466e3229e814f6053e053f020380b900b9707b3a331c169c457a442d938191ffc8aff94910a1b20ef1f4287b3a14951ffccdf1459f02d181d7685800257021bc627c943c434b234b9199c0668069f0339c3eac11861ffc8580075da14951ffc84ae043782afd1a568696469721a612e3e86650667019a019ae0670033c81a040d100d67066f01a001a340ce7034901ab80d0c12f50230211850c3ccdce19e20f6a82b501608090cccfa04472243c3eb69f53848f04014487214951ffc8fff2662822d89b3884140232011a411ac09260493838d81cf4075143aa03ab89b5a0e9742c0039d9095c42b063ab055a25d083a690b080b4e22bd2216c198e4c6e4292b283514b612f546b3a35a90cca066894270fff26c3a38ec1cee076c03b701dd01dd68eef077b0d3741dbe8b4e22bd21495198e0eaf450d87c099760bb4d675705c5463b23ff91ffe4d7445d302e9c191e0648073503a981f54cd7803e2216023c94156897422a6e258387ca87ff935380fac0e6603a803d680f7407d02638213889aa64d6742ad4b888292a3ff91ffe0f865da2216000a500a57052d8297c25eaa9e306b3a35a90cca066806830333c81a640846f970b3e07ff81d89461c473e93a94d41439883a780f700fa726a2a2cf88f58855a99750ffe614aa160052ed1e3a0800848666862119408cc091603a281d201d56040502448331c9a628b3e05a71185874b414951ffccd0e074b315e910b64d11039d212b899f439d4433b219941ace12f524d33344915fe074c555f21af81af606f0037c837ec1c1c19390fbb82c380b401f8e1d3739cc848f0afa02c2117443a641ce90b449c360b8a8c7647ff3334899b64ce642ad133f9188c0c4706470160052ec335d94b70ffe667ca160052ed1e1a956414960a4a8ffe42c004e3452ec4ced23ca133b9095c397823c54601850dcce7850791e5099cec60151f08dfcd538cf79225e4171518ecc7b963dc22ea8188c0c47064712e841f2e858495810ffe4727839581cde2993457f816000e5cc2171cb50b3e2667239bc169d1eb20a4a8ffe665da1568938cc7ac452f8160085601d960802890e4209024a81c7d1eb618ec8c8f0324039a81d4d03ba169d1ee292d21f0a627810021ffe457a459f132c10a1c0e4f03a292f887ad43ffc995a8b4e0ea10fff265522d383d6414951ffe0b4e073301ee40ec4c73e264d03cfd0a140f2f47ff82d1c970e8f9a6440c2fd8292a27e8628086be06cf836a81c540e2f11848e5340802890e42e2a31d992c88b4705fd131c9099404d946d7a35dc0d9806e106e381c1413dc05055d168141118cc192f0324ac69d129e05d64215025994488893a31670fff26350f1e87ff92f8078f41d940ebc0ebb071d4b6b87ff931910a78072c03a5126943dd414950b888fff261b01f580ea207b903e8130dc143645a0459f02d1c1f34b9d01978925649872886608e7a19910ccc8cd643328333819ae0676068f81a780d1c0d4f261ea28dc11de48810298304148e184117173f4c3b25f4cc0d82e2217a260843ffc911a8416984e3ffa0802890e47ff3306908d208d604930249c0e920eae2594a331c169c085b2613230da15842678845e0a1b074d2161093ce074e42d01256465e219426446074282e2a31d998268c460623819180e73261697c2873207b7c96982170473d29fa1322090c8525431d23ff9085c11cf433221999199e8cd64332833380cd00cd7033e01ad80d04068906b50353c2bf0064265f5a14981476091a446d816b0509888b702742307c185c460f193d10164af747eba5f22473d199e8668068789b68ca12486033b41e962e04286e5d8414951ffe4b774527014a0146e4bce44b3839e80edc07740775a3bbc1dec34dd076fa3b5914352ec2080085c447ff92eb90a780a7a053d81d241dbc0f6f03dca3ddc0f7c0f3a450d12ec01ece9a500f7e82afd1a568d2e4b8fa19940cd004e404e3013980d100ce720d1055a05a745a082e2a31d91ffe47b1202e0563c973e8ba70647819200ea80faa64ba87c487ff22bfe2e7c3ffc97084ad465cd21d2a4b6c1005121c8fff25c6a11a411ac0926049381d45160c0cc705a712a7873b525a4937a8b3e214a9165495307fbe92d249bd459f455e82e2a31d91ffe0c46062381918191c0eae03eb32b49160c076558e3cac1a5b381d941d8e4b6a42ad03abc94b04b6e476f405c875d81d783fde8e768b8137e1252c03aee56a41495095c4b1b442d821b810de0866021712d6c1dbe0e5b07b3cad487ff92d5112ce076e03ba03bad1ddf2d2e0b8a8c7647ff92d2917540bab0322819180fac8b4e8af50fff2590929609684853c076f03dbc96461ee60800852547ff9017024aa8816445d01999199e8cce033401a080d120d0f06b504bd4965249d503dd11671167c49bd4285044dd96443ffa0802890e47ff81050124e075145a7455e860fc60a82e2a17500e6c075407bb9279492ac171518ec8fff2547b2c15174e05d40647819200e6c0754077783ddc1f54caa018e38563c4f4407ca43e22331c169d032a080085c447ff92bdd12ce04b404b5012d81c7c0e7a03b601db80ee849f91dd704004243217110c748ffe652c12b4095a88a7a053d829f808080f674d2802afd1a568696469725c7d0cca0cce0334018440cf20d67066f034f819ce1da7032121185111c8c96064d024bc58fd01702b1f1ee20f7c158f0f8d05c5463b23ffc0ab44abf46230311c0c8c0c8e075701ef80faccaa018e389e881f2e8b4e94b5052547ff92abd0a780749076f01e941ede07b945a702c188af4cab0450781432116c286dee741005121c8fff202e12a7508280469046b02498124e075145830331c169c4a9e47ff2186a1584c71e507527540a4a8fff9485053a18a49fb48292a3ffc8b38c5a44507814281e7e9f0265180d7ba5038171518ec8fff253da2e9c0ba80c8f032401cd80ea80f7707d52563c198e07c4458302d388b4449f58197040042e23296094de8a7a053d81ef894e00f674d280567055fc156a529d01702b1e4a6a47571291c74bc171518ec8fff252ca2ea8188c0c470323032380fac87c6458302d388b4449f507cba286d517d291e3dc41005121c841204950395e2ffc3ffc948e853c03a483b780f4a0f6f03dca2d3893d449f5210b8f6a8292a3ffc80b84a2a03a883d680f7407d00783b28bc94748b3e118649bd8292a3ffc8af4c5a44507814281e7e84f40f812c501460c8d020a4a8a5b1c47a286c167d16820802890e4292a3ff993aa8414023482358124c092705830331c169c4a0f452d84bd585608d6746b522bfc0cca0668074d2286c17f406760667c9e8a4fa83a69874249d4450d82fe80b4049e70e9d040042e223ffc12ce04b404b5012d81c7c0e7a03b601db80ee80eeb477783bd869ba0edf458349f087ff22bfc2660061e498b9da7866382d388a36852542860286dded4149514b7169289c2c85518ed075402e2a31d91ffe0ba70647819201f5487c445a70331e06841715198e0b4e24eaa2ea893025c068ba517020a4a8ffe64dea1568938649c94232016001cec84ae0437b70b8200212198c283b4463d62c7543b2c10011ffe080f071b039991cdf1e7e0800848647ff9269910fc087f038f039580e620e66473503969169c457a442d81c710a4a84ae022f2339d0cd00cef08f3048584cf49a487bfc5d287ff9264d08c8073c03a281d201d3c0750475303aac1d2c8a1b05a71085c845a874c457d45d182e2a31d91ffe405c23dc325fd17540c460623819140c8c0eae03eb22fe814360cc705a7031b98af4b15a0e2105c5463b23ffc116c497045d38323c0c90075407d52331c169c45bc58e389e8a065c3ffc90fa496c62e907baa4b20286c92ce8fff22e007d087ff91681169c1d8a0a4ab1c702570c55a4a9c243918ec96440324a13700a323a29092d0679467b219940cd006760667b2e687ff82fe81436487e07ad01f400f90858122d022d1c1f34b2f124712216c239e8866033221999199e8669466b21994199c066803350335c0cec0cff0346035680cfc0689034701ab019ec0d0f06b50345c1a9e4904079fa59f053c20fff171321af81b3e06d4037001ba81c54071a0fda1244d14ce4914078f23cbd0a4a88df2444214983956402e099522ba92208a3f19108a778243214951ffe0f1e54e0b221411740530513f81450123488eb664b04014243214950b888fff04778241911be08db04f5824690940051c22cfa55390a60b67843160316c09820514027101148173e89b60783a2eb809d284f40ac18306c09b2b32954c60daf87ff8850072f2c19410cd819d919dc8cef4332833380cd00670033c81a040d140d1b069f835181aae0d670340034681a7c0d6e0673922381e3c89e718dd322fc1e7e88ef24012a0c8901d206e13f40a3f18a0213282cf806be0375038a83f6848ae053ba1450651cb3a04f81212e0593035da080285c5644d013651b5e8db646bb81b040d9806e106e381c140de409ee028221415634e885706330a7cc2b247c09912a8d7e44f7235fc6e3421d83e0486bc46bd036680dc831a70a090fff0797a149591108526028f472b824321495904414c20a4a8a3602930c9bc53bc149511de0a378df70b4e84d3040144872149518ec8fff020a011a008d2046a046b02498124e0751440f8247c198e0b4e05fd0286c1f7cc57a47dfa216c0ffc0e7647fd8c71c095c315607fd03a694f440ff703fd03fb81fd40fe603f89212c0e9cb12b055582dbc6fbc1c9358afa37e90b600d7a038a06498243214954280397960ca0cbc4433606764677233bd0cca0cce0334019c00cf20681068701a281a360d3f06a30355c1ace0cfa0340034681a7c0d6e067392068416486be12c1261a10c4a062c2410b1fdd0e848a360b58a5b1637dc1d0190140e8760ac1200913d6a47148450a6723fb81d010e8488df240503a1d82b0480254191203848e2fbe60a4a863a4627013e0aad472291b8e86e446bb835e80e200706038a23368292a17110c74c1581b3c214981474051c0b3c819098d24a46a0a4a84e20871a26d88fd40e874477828dc0a60c6fb238611c7d08a51c0213f4167c03ee23f780e8488df03ed23f190fc88fce43f4b1f5d0d7c06e512c1214110c4a04c11a1016b18243214951b1c06dc022d026e81f6e8fd743f603f6d0fd407f047e781fc91f960fca07f3a3f1c1f6c87f643f0823ac0ff207d9448d21f7908b80a2a024e21624b58d090e14ac3ffc1f0c87b403e201f081d2e07c68f470401448721048125407368bff052547ff31e7c0f6807c403e101dc01cb404f2213f31dfd25f88afa5fb308b60292a3ff909e4058014c98df382b1e405c23c191e4d66b518128f20b35b23008ec7a3c311e2d1f1e858223008761a3c3aa9c5143609e77097477f8f0307a942c11180475d410e051b8a75e52748a6f845b04004243214950c748ffe459f11d351c9c074407ad8122009140c7e07a7213c80b000b4613b121ea90eb8856a0ad585728095c086f09bfa34ad0d2c8d2e4697a1994199c06680335019901a7e0d460359034f80d440d560673819e060beb979452d8142827e80816446f462c8292a3ff909e44621074b01ed01e9e077007c38396825f885254257118948e7aa829711f052558e38c558198e0b46050d81f058db6c7214293029381476051e197883cad8e5632e6597590f4831d219d919dc86650667019e40d140d67068d07db8b58d1bb88df63cae0c748664068701a281a360d670a9cb1b78350291cf04db027ac222888de0321248b91656064c02a49a538292a18e911b605160483219d90cca068a068d8359c13d6282d22290486448d2400c0cf2921a65cd0525431d2285c11be324902982241914560a2a033b219941ace46de0c8504864292a23b811d60f2b450b8c9240a608a2a048d243790cf288660332885000cece5e6090c8679067db31b83c6250848d76885b08e7aa7450cc886664667a19a50d7c06650667019a00cd40d9f033b01a401ab4068e0356035a81a2e108a23608da103c0c1495146c0a3f03cf2142811ded9ee0800852542e2218e91ffe466e4201023b80f02c68844fd0142882aa21ed10cd8e5e565e206764677233bd0cca0cce0334019e40d140d1b069f835181aae0d67066f0339c62841929446d91a4013d63678451d0190916dc335f0ca3c1438292a18e914540530451d0190966be0c4e51c5052543cf228fc8c708f2b42500285c11be21401cbca45d90cec8cee433401994199c0cf6034501a001a3419294b3e028a83956ce8220c8a232211504004243214950f02c6434285023bc433621401cbcacbc4102c86764677233bd11bc06650667019a00ce00679034081a281a360d3f06ab8359c0d000d1a069f01a881aac0d6e067389675121e051c2316214c16cf089eb5419013e1238414950f3c8a3f231c212801e568a1710a00e5e50cecbb2b19df090e631984228092c8a2f695b0d9e46cfa6fed1af406be037201b89a15410010b888ffe430f211850830174963e105254257021b80a1895f61ffcc61d439a01601435c1001090c88b6230b1184910fe3f7a0e39040042432119408ccda3680b846042300c60882e2218e909900b9f4809c6098264100c831306428ac783ae80eb4c0f70eb346010ebd075a44f3b7c98292a12b9fa641005121c852547ff23ffc104c0827021f012501c6e07280733a39ac0e70073922f1a2cf88bc88b460279016000e608e3a4ae8821bc095c12f54d870b4e1cb7052547ff213c88bbc8afa849145d6072f3175c1cb685842123a331df4f4f78a1245173d39d285a21c7507b445a742439eed02c1a123d16e48b98b1c71ced0c7662e2a323c0e6c07c445a70c71e2de5170d638e38ea8b7e8fa703e122d3a14ad16f48b5f167a638e4bf28b2a0ec703b2c26c8292a296c14be090e62d72249c0ea80e9745a7115e910b6a3e68b540e5b22d12a82c97e42439169c45a2449501cd80e72457a450dbdcfa2ca9165e0774f73e2bd4ed2c292d0a558af41f1a1ffe0faa03eb01f408abc3e1a0fa40fa7852b0fff07ad23d7c1ecd0e1a0a4a8ec742570c71d17ce0cc703c2a13d00a4a878543cca285c7376079062bf81e85435842fd0f9d29f4451f813280d7c06e009d9052547ff23ffc8abc8c3e073781ce41d560eae077b01ec40f7c0fae03eb213c80a4a8cc7050d85c050e208e2643b2a35dc1afe04ae06bb01bc48176a9861ffe435b22aba14380e50074622a587ac87ff915450e70075603d91152c7d5c3ffc8a928e6b075383d780fa89fed172643878292a3ffc898a865e02940295c14b60a5e052f84bd553c60d67435a235a91ad686650667019a019ae066e033b034180d180d2b03470333c0d4c0cf722942393c0e520e8e21c30f5a82002171189a2c4e02278914750968096a0757b146d10dc13428a04451a050dc018a2818517c8a12040042433141908ca04660467038dc763e8a1a039d23a190e8284814ca689ff821f0a64d6fdf0df281909da1226f1981872ba95b82002171114de422d627c229e814fc0e57075da21b9dfe466050d7c4181421f038dc1c7499388169040144872119008d208d6071b039e80e92439f4537866051cec86be08e7838a888f439790e9d0539053744dc835f0ec85efec267889a444d8473d4018a00c211901c6c0e766035b0d84cc0c1d2600c43ffc1ccc0e6703a801d441dd607b918e523ff91ffe0762457fc06ba1bd046600802890e47ff912ed0824049421240e6784cf422d87ff90e0c8944075003a883bac1eb407b904cf10e1d0d7c0e2a050d87ed063948bfa0c7181d89461c052547ff22bfc737604ae2191b1c78200a2439871684640234811a811ac0926073d01d2487860e9a6248a29bc0a70053205352192a2479123073b4401d1c5486be89150525517ac487836c81bc01c1cc7060a4a9981435f01b700dbc0e060715111d1095c086e1da7911e873e81d3a853a8aab0c9ca724d0e0c8d7a1bf50bfa1fe0886bd0c72862c03128fdc512ac04864292a18e98852429d03a72168065e20742446f9114988260e8744778c91d146e09064515028ac0cec8665033c833ec1ace091a4d0f064283a030fcc1d0e88ef221d224190cec8cee4677a1994199c06680332019e40d020d1b069f8359c0d000d1a069f035b80d5c11cf48e308ef20aa824190cec8cee4677a1994199c06680332019e40d020d1b06b38346819ce11cf7df30ffe61fe21860853a074e42d00cbc40e848525446f90ff588260e874477828dc120c86764332819900cf20d6708e7a4058292a31d91ffe063106330ed5c0c92bb2f4567219281aee0a8606d78136509b484c1025c05af10cca068c034f01a859b0d0fd43a050a740e9c85a0141610fc509c40742617e83a1d325ebb4a3915074044dd01d0911be0e7e4292a31d987ae0e874318831980c92bb2f43250e8a11aee04b806d781365098216bc433281a30486884fc4515334c8292ac91d11de0a2a04832cd300cec8cee4677ab908293623c40332833380cd0067903408346c1a340ce77df30ffe61d02255814ec0a6f073b2c71d15fe3b2105f38634d0d7c0e2a21d0908bc0ae8429d03a72168072f491cf433221999199e86650667019a00ce406760338833d853ec88eb0b618742917a852586638286c0b8a99814aac01af81c0c0e2a0894a2e1917f412e242b322b392a500710426ca13691aee05f202f221a7a1c31085853e4853881ed0d7b86cb074503b601e9614ac3ffc1c6c0e4f0733308583fda0a1b763f0ffe457f872e84ef814e40a740a660535829b81ffe099e027a01c8086d68464071b81d1481ec1d421ffe4363471f039e80ed840f61dd706f007074289877f839fa1b041af98a6d0d788030c6e61ffe0729213c0f5a87ff82be886ae8b060ea30fff21aa22c18733c24390a4a8c7647ff23ffc8688850e0288814481c9e074503b601e941eb487b2027942788583014951ffc8fff03ea03eac1ccc0750077581eb00f720a1b027910bc912ac0a760533814e48660c2b00ec50fff2196aec8615043ffc17f418e30c69a1af80ec486e0071508c3886290a8208028fff078f29dcc0c7286384797b0c090e0a8d7706d78136909b289962181882a98e3a10051ffe39bb078f29dcc0c728638617d820a91e5e8fff218121c151aee0daf026d225ec783c3ffc325e1ae6079fa3e6911de05a0828305c5422c0265809b284ee46d7a30a817be0d77765f052547ff87fbd095c31b9215810ac50ad43b2118e3a2f9c769042de4fda238a90d7c22fe10a48dc3873763c7a0802890e42e2a31d91ffe18d00c718634d0d7c06dc036f0379c1bde07000715015a4461c39bb214f83c7914eea773052301488147e0639431c21925092c862a0783ae6111aee06c2036601c14765e9adb02f8817c0316e88fe0c6e062ac6fdc20aa1fff0a820a4a8528052b8296c25eaa9e306b3a35a91ad6866503340335c0cdc06760667833de035c16043e4414500a62cc061556056646ef21bc51aee0d7f038283898d73509f90f84c2830583106150e028e0646bb81af81aec0705037808d4881e08ace4537096a5153466e6843a858407c7aec84848a1d86121c8c766136214440a240f4f44cf01495198e426d452d109bc84e084e284dd41ee1d7504b2457d421c1d7542691d754248457d02c1a134509120ed5092484a0425f06638286c75309421475f308bd3d14255814ec0a6f029c842291d7c8d9f57eca1af817ce3b220c69a1f0510b63c154f45052545079092d0a72394e1d7d0cc71471bb1f9d90a7a284cf0286e116c267883dc84e28459040142e2a3ffc14fe054003d301ee00f7487b443af2267883dcc23207b5a1610198e2e4640c505256117a285c79543ff915fee6ee198f006283e4052547ff222d8095c421c43e89088115fe39bb45079080478343e3d0b0831a558aec185a0fe908208420c21503e4a16118ae429be10943ff915fe41b528a305391380c18186638286c7f108afa02c20a9e57376a8e373790f5e050d83ff984008aff1cdda3bf909e8e6f20a4ab307564cbdcf8292a3ff90cbc0a5b20f9a3d7814363dcf1983a2bfd505c286e03941ec81f4c0a1b136ec1e38292b0769141e052c050b83ca883c287b207d301e4513ce0cc720ef3b1f879703c9c198f01ca0a72108a46cfa7d74d1a410050a4a85c547ff3071914fe054003d301ee01efc23e302791072c14360cc77529108a4367235dc1bbc0b0640c541b743d903e980f2289e720dc27c091af686be06cf838a82114100705831f66a0d72953a0c0106420d3c35691abe8665066b819900cf20cea53ff0a6f08452367d0d7c0d7b070708d4918b4243918ecc19945a7816a00f1cc19120cd0331c17f40a1b02e0a44b518bc2c1906eca57114ec0a6f029c868d08454863d11b6517213ce3c7e13ce1e3a3e048d7646bda35dc0d7c0701071502c18830241850803a5858487231d9169e05a862bf0a764205090e4292a31d91ffc892b028881448144e0f5e048f01e2913ce4170442d813c81436f19682b6416c03d4a16120acc15a817f40cc7050d8638c31a6a773035f018e50d8c06de070b0ff781dfc84e044df225ec227412c8e544331d15f4c6943d4c100108ec08ea51f506a44352a1a991a9e86650667019a019ae0672033b019c419ec0cd60c912473c08ec08ea12cea596820028ff0c1f41001090c8525431d2237c120c86764677233bd0cca0cce0334019e419f60681068d81a901ace0cfa068d0349c1a7c0d6e03490517c5064411a4293028e80a38410603212246946d205ac06270a1310b2084180a9504864292b040831d417640bb032e64217019990cd290de4667019a8145c8452033f0345c2510894e44f582cac88a4237d4f6c17110bd00c5b140d0530480c85b1d1454064256c78a12848d4478023b60525428537da84f337f38fb3096150d7c06f0070708d491ca4100581b217160a4a865e02940295c14b60a5f097aaa78c1ace8d6a46b5a19940cd00cd70337019d81a0c0d2b066781a9819ef035a0db206f00707236482e2b0321174f034a2ad8a4f281a0406b1d8f0ffe457d0160015fe07c443e52aaf93ebac5da0b8ac0b345d501d95143617014388238991aee0d7f06bb01bc480d68ffe42c002bfc0f8c8f9745fd07c094ec4517e057501d88112c08b2055a64e046863ba953a10a1b8085409d204f896150d7c06f00200a171514363acb5423bf578487824bdbe542be8160cbf66080285c54537814e4211486ce46bb83778811c8a7f02a001ed140c491cf057d2934a00c22be880d8bf6623b605a2426d407c42ad1020c14363acb4ac7a3e187ff229bc0a72075e02c00563c805afc9a133c0a1b203ba14e480c4422a80beeb2e1ffc8c360a2f84dea038c2c1a00c4286c80be3acb5ee8301ae0314f73cd1a41001090caa0b08e78118508c0acd94497841b0fcb43af90ebc3bba346904f4147181e0200c410050b8a8fff04b7025bc1c7e0e7b076d83ba80eec877903be10105808c0a1b2021a2cf8169c0b4603b821d617bba3b9e0a4a8758450b876a9d1c402a82593ddea01e8331c14363a388053052547ff22cf880660b4e03b821d61095c086f02c0370b8292a296814b60b4e03b82c7503ac455d809a4a36570690cc70292a3ff909e4402103b822fe846d62bbe75290ffe445b01600271a076844f38ea5112ac3f4c0eb104014487231d9116c3f88421f01100088204420443038dc1c7c0728072b839ac0818081e02480fee90a6c0539071d2ff4c7fd40e5b5f6b24e346f9c0e46472f2ffcc10f618d3435f037ac1bde0e2a7fd70c7646c32361d1aee0d7a037b0389c1bd416c27f85055a1f0daf808330286be036f037ac1bde0e1607150ff607c3a85c5463b23ff90c2c0c9f02f00c17863b2ff047ad421af5e9b8649863b23ff90b000aff072da397917f43e020cc0a1af81bd60def07150ff04435e86395e9b8f5a8324c1c411c4c8d7706bf81c140db406f163830ffe5fd28396d2ab03fad457f83979410820b2435f038384b04bd5830d105255f55238e97c020c764cb021af84e3444a60b8a8ffe42ad01600271a37ce0723239797dc689e71042082c979b296c2035f01c511c1c0e1f0389035e820c80dbf06e7818e135dc236a06352f2e917be63aa7eac3acb5fc207381fbb41001090c84080204821fc0e682391038e2fde85c66396a1ffc8580182fac1354c9cfd607ed4073a1fb809c3875f452b0894c3ff90b000ec6075d84e3413ce1d6a080084864292a3ff9095c3f5742c0021bc7ebc840a023281199ef2ca1b0080085c45fa6229e814f67cee4e1cdf864e1c508212ac05390845284090da286be0360838380e240e2b7e910ffe42ad016006f9cdfc208008ffe4843aed2120c833a103128216c77e006384316064bc7e6c37e11f96210241cb485806e110486431d2287c0a200f4e43ae21ea91e6eb7411b873acc9bf08fc941d8c0ebb075f2563870961d6a0a4a863a47ff2dc387ddc0f671c4901e791e5687c1474b03e1c65e208ef100708f1011be388f1e0a8850043361925433b233b919de86650667019a00cf20681068d834fc0d000d1a069f035b819ce3ef95f7e8f2f5238c3ff90c3006191231a405824321495739abe4912112b63c2d8e852602520a7b4522ca38a080085c447ff2dd040b003ee6453d029ecf9ccde785c38bdf66f9d08b61f6b0286c1d8c073a1be704e34210e2582435f038e8553428517ba105254437812b814363ebb429c8faf47d9a8e6b7d7904014487231d96f9c138d169da22181cbc8e4652c121af81bd60def071505b087ab219261c6e10877ba1040042432fac508ca0466071b81d486d18a5825b38382d9f57239ac50d8e2366f9c2d3b472f282cd2c141005121cbe264232011a408d408d6024903a9c10340e975f4da14957c38850c7be90a1b05fd09d550c7286be038821c451c4c8de706f7835dc1af40d7f06e381bf00e0a0dab036d01bc41cec852542e2a12b87c6a853903a12285c7ce8856a1cdd815a40e80be75442d82b3909b4a9f002f204c098a73e2c87ff23a696382885b046f87e380e9c85a00a4388f10463c2434509b0866c428004854332833b919de867903408346c199c0668066f01a001a340d3e03510355819ce046142302f9240e80be450e45090890c3c8e8746278313863ec7e360800848648378114100cc12190a4a863a43a02b63c39140e8744778a0c8140c8526051d0129053da06425ad2091a9726a14950ad405691f15a216c0e848a1710d80f0543a741715159c856658a50f8151234f88d1c6e3df01d2d040144872f7d508840e6b1f0d8e5b827007219d90a085850d82fe84eaa8639435f01c411c4c86de070b035dc1afe0705036d01bc41c7485c55effa14e47c040ace42b32136509b485f202f205d68292af73d142e1c922252bdfc10590e5e863b215a83c6e8ca70390a13d0c594f0547cdcf7c1ef9cf770292c286c210e14207ba12951453789d590814279c09e8c1020800848642320119408cc0e3703a9312f839d03b197be439ac6f9c05821cbd26dd763f09ea7597368626f504ae04373b2a8200212190a4abb21423281198080a0489039d212b9ce644229d65c216c0802890e47ff8f1950880044102210221809280e3e072b8399d0818081e024701240198e0b06071d22fe818ecbcb61e67af6757b4887054707235dc0d7c06ec06ef01bd00e0207100715018e10c6006494328018a47ad43a2b62bf314e455582dbc1bdcbc0346bd01c50d6dc14950e6085a007df285000ff80ff603fc012b8782a3979472f219d90cca0d0e034c8a6b81f748feb07f301fc41fbe3d80429c8279c410820b25ea68f560fd8c171518ecbd3242710f5347ace3d580c3421af81bd60e2a038d082c914ce3d6a0324a16e823a8057942eb215880bc015ca18ec8650064f8ae6837b237b91bde8d7706bd01af81b5e06f4070d01c501b5c3b4911898315d458a1c860b8a8c765e9a8f4dc0bac8629054b817800c92857258a88e27863b23ff90c2c07054383238391aee0d7a035f01bd00e200dee0386038a80c70bd351e9b830ac0c92857a4328015882b8c31d9196cf28a0b8a855605ef857a8723226dc1f6e8fda07eb01fa07a3a87054383238391aee0d7a035f01c401b7e0dee070f082c90c70a2f80533bcba9e85a389d0e288e2a46bb835e80d7c071006df8373c1bdc0e1e0c3428be02d843cba463521850c754171518ecbcd945338f3fc30d086be0370037bc13ae96c204cb992b82e2a31d9325e072443932237c11de3cf1435f01b801bde09d74b61017c4c95c365c1b362bf2023f01f691f6c8fc643f303f291f8e0fcf43f081f880fd487d943f001fb10fb087ee422e01fc11f7687f247f787f4863b282102c3696c20381219251af40650064f837a857349d550c7286be038821b781bd60def0715035dc0e0a314e039821495095c3c15072f282c90a728b3a146e2830480c91d882e2a5b0813ae85f118d53cb24d64a1af81bdec53a18ecbca14382a1c191c1c8d7706bd01af80e200dee0715018e10c729fd10315019250cb42bda78d43150072f2171518ec8ffe5d9082bfc73761e4f07232279c0e42bc8743150315878e605d64c342265c0d7c06e007150276913ae865c0c932755431ca1af80e208711436f01b801c2c0e2a06bb835e80df00d9606fb02c3c08e205944c59272d00a6c2e1a0b8a9ad7462b01c510bac8d7a04cb82f7c1b7e276a0de88deb46bb81af81c4eeffa18ec8fff1e2e2331c0cc4066007ad019253eba38aa121c8c765ddb2eef177de3bbb428881448144c0a2703d281244190e06440583014950b8a899e05fd07c0910ec0d76435e21b0130e084ae06bb835e80d82062c06dd037780e02071006cd036fc0dc80e1e0707818e578263c2e431901759178c0aab40c50f56423f01680428032e6433b219941a360694034c834fc782a29ae1e0c214e413ce04d405c321e290a080b67091e319a82e2a7eed21cec61a1ffc8aff72f505c547ff231580bac8bdf02f8817c040c48a96059301ea5170e8aff029c8e6ec09d81e2a0c70871046bb81be00df84c3a30d09ad74eab108a508121b450d7c06c10707061a14eaa8e2b031287cb05e8a1e525c86eede0800852542e2225a8096c076c025702fe83e04ae3106bb235ed0d808ee646bb81af80d8205a00388038a81c1ecde609a08d064683a1994199c0d1b068d02c18777e3aab5de581dc5754e076644f30ecf954d265780d7c19390c3429d5535dc062c11d903b991dac88ef307d2102435f069d53aac3ae87770908a4fae8d9f8583052e4f8143ffc1dd60f5a03dc8ee9125ea8d6746b5219940cd0067606678ee9c3b14ec8462d0e7ca1ffe2e311cbc8f9a8292a3ff91ffe099e05fd07c095c62076246bb21af11af6a3400c3823e69095c0d7706bd01af81e7e862c0388037b81bfe0e1e06cf823bc0b400639424228500433632f10312819d919dc8cef4797a1994199c066811e20237c0ce00679067d81a040d140d1b069f81a001a340d27069f035b819ce3b6a03e422bfced6c24390a4a8ffe42b50ed680b023b42024b21280212a8a2a029825ac448c6a0d1430ca47187ff215f871c2ec961bbc86f146bb835fc0e0a0e260c9c85e79d97c1495095cc58e1af692fd761d08ea31e129db0dc90e0e762106d14d1a21b041c567ed21ffe31d31f0d04864487214950b8a863a448d824b81234851c023c840640c848caa142522dec18d4889e02ab02f7c57bc171518ec870507139fc18332bb289018880adcbc419a019cea46a764619da486884854332b8bd8537ae329d170ffe8332868a82e2218e9759685ce05cf030fc0c4006210311031fc1cdc0eaa05c78eb447602dfca4eaa992f30d105c5463b235d90d80987046bb81b0418cc063103880383c0bac98b90c930ffe42ad016000ec885254257021bc75a6852544cf0e12c0b440791549d2e3a917ce067246732339d0cca0cce0334019900cf20d1b069f81a0019de0d2e1a718eb741f3cb86a03d121428466444520800bad5455b02a98102c8977022282378c7d41001759c166a1f2c85825a771d9d03e2ae1e43b2423b825ec2afa11de8cc20800852542e223ff975563a98429e029e814f6053e053f01ca81d1e0ede07a383dd8101c05c805cb813c8755eb7f10292a3d9d34a00ebb4257021bcfabc14951ffc8f6a457f9f2984b383b5c0edc1f096fc3052547ff22bfc52b6885b0757a12b80a1804d0468321a110cca0668033c8339ced3c14951ffc84f2752907787067040142e2a3ff970483a41453f815000a820e5603a401ef075068afa137fa1af80de00580508b3a7c149d21d790b4407b445830819137fc2f9c748826ff435f01bc00e240ac6031c218e50f68862509bd21a910d4c8d4f4332819a019ae0672033b034ac0d3c0cf6066b0e95c1ed6890e486d84b2c08c08461444f0842c4108088702bca44d884942a1c749c0f6e463383ced0ebc85a208ed84781b39c1001167e075e48ed82af9154c0816446f04cf916ae16420b040f6b5be713198200a1715744c896e04b781c780e7807781d1aa2be84f26b7ce261707585d1781dc146de8be702d1293a85fd236f857fb7ec831881484282c1670153c2b1a0a445c360a300c16137d388d1ce722be84dfe86be070701c480a4a8ffe457f89c081cb40e9607c381f014308870146bb8389c1d7c84ae1cfa8e839142e927e1ffcb3a108320927d0f828638431cae248649223c40312864bc5274b88f0c92a1e790c300619033b233b90cca0cce033c835b848c6a0c210b6634e62d6b80128bf04004243214951ffc8528052b830d825eaa9e306b3a1ad11ad486650667019a00cdc06760683019c4199e04d244d32e7504a00293e420c82059108e045e4497ae4a82002121908ca0466527d316528bf116b09091f0972af1165527d05254286021b84062293e4230219d919de86650334019c00d480d6703570517c6fc0a4f6729c14960a4a85c4431d23ff9095c2a0b150f8c71d733a38ea48e7a19910ccc8ccf4332833380cd00690069b035680d6c0689067b0343c0d340d6a1c81826d8218e3904617f05c447ff219c919cc8674467521994199c066a066b819e41a1c069906b3834dc1adc0d2606af826d8720610c7185fa30e90bd00c0e2c59040146d781bb01bbc04da426ca25ec097c082a454f1fe582d0389882d02e3c82432dfb010dc20310230a1181407a12f51cb22517d0d4886a64332819a00cdc0676067b0b36520d8092f3f41040042432831852e6293c46832341d0d0a86650667019a819bc067863db0525472d03a581f0e0ebe4257026780a4ab94b42850285c6684ccae71ec18d34d1a063400d7c0e06071509bfd71262fd943e0a9e89543e2a0b1541a18b00ae8391d03c62e4c4726486650332019e44850e2523f4e90d20a4a91cf4433010b80cc886664667a55080cca0cce0334019c80ce2068e067b0a7d90f0296ca03cf21470b63c17110c748ffe5c7e8e3a9239e866443332333d0cca0cce033401a401a6c0d5a035b01a2419ec0d0f034d035a8136c390305cfa431c0bd0e0d60a4a85c445d7817602a3c294c0a6106724673a19940cd00664067787e9d9734216c719a078c5c722e3a90ce48ce74332819a00cf20cef1c4b38948230a118120de044502230114086f4e2584f441fa7498505c447ff28fcd0c2408a70230219c919d48665066b834380d100d6706af826d851c092f502f4030e9175ec2fe121cb89c42b50e30169c2312b0caf02e1d170c906402d8816e45c5e125a717c1fa752750be7716f0cef43340339c08c088a60228a91a93d106c044dfe9f9410c22811032bc249f435f01c0911be1fa706ed01bb81c36071206bd012150e140cef43340339c08c284604443822785cc6a1420f80b89603e0a7e9c4280242865cd34e11895a1378fd3a1079a70a11b870701c4835cc7e9e0a4a8a5b426d0400424323ff90ab419801c250e1f110fe299345f704de9709606a44391219940ce4305f2b1d040042432da41c3c41689c0cce19d10b63872149d2be4509c4dfce1ffc8bee09bd2353d19ae0cd608ed86a41c18cd38418ce1fa84dff099e1c258e18c5f16a4ea17ce137a43532353d0cd00cd7067b035a819ac12f50d498e0c523c038505be704e34536a29be5538ac8c8c69a1af84dfeb7ce09c6aa71827137c9839a01d48706c0ec6580d0e0cd0a4aadf81b73851456d968a5b10a00b8f148688cef4332819a00cf20ce72187086f1d8d15f835053825134d37f31e3f2118431f0ec6039d04e306cde1d6a0a4a85a107cd83a6c095c37ce07c72160970e4a5a97fcc12190c748a1f0288039380e880eda03d203d6c700a38171e9d293a45f39a9387ff21600603ee04e62761eaa0a4a875c4257016885274937a43522353d0cca0cd70339019d819ac1cc84ec9295b442d8dff85c621eaa0a4a850c02d02e428292a7c094680187043ae23cdd0c5804ae0477814280b408cc2133cdf2e3e121f160b089c0a10deb4ee0ad4c69612f6044c456531c84a2fa1a910d4c8d4f4332819a019ae0672067b0335949fcd37476fc19d93652c5520c601c7e431c267d037e41001090caf674242223a808ec71e60a4a8ffe42790a65926f4b03d1a9f052547ff213c94d2c286dbe4ccd64455414951ffc8fff1b832255814ec0a67029b0dee00fa80fab073301d4009e4058003b1221bda83412c82114895f0367236791b3e8d7706bd01af81b74071006df81b901af606e207070a74520c8085b1a150de79bd142d19717c14951ffc84f202c0379882002121908ca046603a903aa9b474dd65167c0b4605bf0ddb00e380ec603b201d811d6ea9a51b9c23ff917d605f409bd21a910d4a86a646a7a1994199c0668066b819c80d1806900355035680ce20682034701ab019ec0d6a066b0118108c292f514da8b63c110e07595adab5d78292adc205c38b76114d2a1e811f3688ef028501211293690a20a4a85c4431d230fc0c40062103d1214291974421d5c5e06384312818b06e8237435b87017110c74b7081ba022e68171c05ca031f03e6d50d6b07e10a00b8f148501f260e380ec66e8105a252e905255b8981d900ec08eb7475b214206e6828d60dc80572863c41d66090c852547ff217d026f486a44352a1a991a9e86650667019a019ae06720348035680ce20682034701ab019ec0d6a066b0118108c292f514da8b63c110e07595ada814c12e2c281a0b88863a5b870dc2d0c42b40a0a4a850a050b879293dc090d128009b0e1cdc18f327cd0400424323ff9116c353a46638dbe910fe073407370160060c8a64e0a4a85c4431d23ff96d908b9a05ff818000ea40b8e02e5031e80c7c04f202c00c06850d68be71b718ec68292a297c2596931728a305254437812b86dae24344332819906db28b461b698f9b9b65a2ca9b6b48cac292c90d10cca06641b680b8f14850b79e13f408ef0c91290a060fc1f261f36b12b189221378292a17110c748ffe5b49a30fc0c400621031103aa8172c04f202c00ba400a4a87644437812b84684232e121a2a4e90cca0be7033c81a041a360d3f1b4e01e895aa6851c0838a24b86d400f9e58958b8bc62482e6a423708ef02cd260f9154c263e099436994633a32c831c21c411aee06e106e3827b912a41001090cb6894232811986d14073a4bc8250059ac4168839d414951ffc84f26cdf2f67446d9a7994e8a6fec0d7c06d4037001ba80e341644461536328483214c1349c063a4280a677d18b431450c85052542850cd8d0c7c1af94c7c3ff90b0029a51aaf8d995167c0ebf57be086116256a5d2121c85c4463b23ff91ffe362e442d8436d53a286644667a33590d7c066503340335c1b3e0da6036a01b800dd40e2a071781c680d3c06a10355035681ad40d4f097a84de85274861e461da181018360ebf43acad8c9148c05220324a12590c9416c044970a111181e8b5b0312b1f7853bac87d2c8886362c0705255b12a297c25968cf643340333c0d4c137a63dd0401475fad80c52748be709bd21a910cca0672023021185113c08870e2101d655a402348137fa54a032bc2184502201af86384870246cb81bb81af42e624369028bc508885b1020e159287ff22d180ec0b5a345f382fac0be8137a435221a950d4c8d4f4332833380cd00cd70337019c819fe068c034801a780d4206aa06ad019c40d04068e0356033d81ad40cd602302118525ea29b5044f0b63c110e07595ae7228d8147e0eb7475b214950a10101902982a0c8181e2017427c05009ae383add099434ad428c08c100db2d5d60a4ab5b0053ba1ba10dd28d7706bd035d81b760eb642840a0c86b6a0530480c8140163ec04f8402f04864292a129014741ad1115504864292a18e90a280eb64284014c109480a3a048d21909125e0c4e53a90ffe54cb0a3584f5c1c4c4dc804f712b94061e461daa325113c0461434b234b90eb28c1b0332833380cd00670066f034f80d440d5603490c7d86aca3583435f0383820c8d5fa0dc004ee426503add6ae43ada1af606d914e8ad5b10a300eb65ab903add0994164044d7212f898b412190a4a85080298212901474a35e14ee86e84374a35dc1af40dbe06ddb1e98292a28d8147e0530475ba142075b4149510de04ae02d10d56451ac9b0e0a4a937a435221a991a9e866503340335c0cec2434467b0335869c60a5b14da81e590b042ccb575306a443532353d0cca0668066b819b80ce40676067b0335860beb51108c3052547ff23ffc0fa80fab073301d4009e4058014e20d4390cbc05340fda2c74d1c54937a435f01a910d4c8d4f54e8a19940cd00cd7042d819b80ce40676067b033580ec4b05f49658d41508c285a107cd2d4401e7e850a0a9facd982650319cb20414951ffe3503435f0a74510b607624257016880a4a8fff69f3052547ff81ba80e3434f242988d3e03fde886f025708c31a73c3ffc0ec48fff02d083e69639c3c1e1ffe0a77451f83cfd639e0fff03b12149510de04ae028509ee04868940063a70f2f4292a285ce4642ca989dc17110f080786173f04004292a17111ffc8fff04b3812d012d4096b025b038ec1c7c0e77073d01db00edc07740775a3bb81dde077a077b0201c080c05c906638cf7517ce0a1b0279050f40a4a8ffe42c00d2e5095c3abe684a0ecf5a2a8cf786798348e451f83abd693e8b3e1a56a1451a014100514ee9d52437421ba91aee06be06bb01b841b8e29d144f7020e8459e722a0802a3401a44829dd43249d52437421ba910740d77035f020a90dc20dc71a15223dc13dc722a1dac8eaf43b32d158691085146807090e463b2d1b90d7c0d9f06d301ba81c540a774523014880c929a47424b216c8125c164c4332819c80cec04614443824fd11ae0b6f0fd084858243224391c1c0712031c218b00b4433794713a38ad1aee06c1037401b4414ee8a36029108cc10a008496447501a39125c0cce386b0b3e6879052545338422912be33cc0757a1b391b3c8d9f4368a35dc1af406be036081c400dc806e207070a7451c5605a21a1503b590a14337945a303b9911de0484433b233b919de86650667019a00cf20d1b06b3834680d24183e497a8a0c83b4c1005099409ee0282210a0985414956832852919e60d07c757cd070292c14950ed285a205158237c254258b2679833de02432149567da0eaf5a00a28dc1476091a43b4a236809f2868c468d21994199c0ceb06770a4f9090a85a111ed05a219d0076982432a78c08c0846148378229c1234892f02d1012150cec8cef4332819a00ce0068806b381a48139e92f53eb70525431d23ff90cf296004332832fc0ce4068c0348035680a6084604273057d461d47550292c1495233033c342940295c14b60a5f097aaa78c1ace8d6b43328335c0cec0cf70cc00cf2d10de3abe08c08eaf4243216880908848544a3118b82d1218699cc8286c330033aa459f03abd0a4ab3ad42b5021bc095c1d5303b4a149511be33a04242a28ac14540cee4fc22333941541dc510de861a0a143b5a1d5e85254257021bc0b441d5310c301dc50b04ce7e1c1cc49611becdba5534995e035f041900e2422e566f30ffe44ab0299c0a6c0a6f029c842291d5e86ce46cf2367d0da085800437835dc1af406be06bf836bc1b740dbf06bd838380b44218603b8a149520c81d5319b981d9954ce5bee0c7086394dee018b0325e1d1c1dcd336f0767a4a183f4a1da666d81d9a090a9fa209f30769446f8121522e28cef444f019a00d5cc7a6090a8484446f14a382c82c6ec27e418e918eec516534a05821f2f29a554e729a5264908460903040042432119408cc9c360dd086ea46bb81af81aec0705036c859194a24473d10cc042e0332243790cca04520337019c8111c6f0a18ec8fff199aa331c0cc4066003a881dd81eb407d0079fa3e19629219261ffe0f2f43a101da81e5c0f2703c923cad169c23403e050fff19938f2f826ca4bc514c4cc68795cc5d83e541219121c863a453bac51d0a40064a024b21909125c1a1e1235074203cc83ca80ed4330d066382d3831a698d0035f072401c0c0b0655410a7605a70634d0d7c0f2705832102874703b6c0f4c07a942c202d398d2c3ff91ffe32e5457d02bfc63948b3e05a3816981f34b27c47ff8c90d0d7c0f0746cfb26d834821a490cca06680332033bd9734850164ac886602170236c86f4473d71e4ca3d090c852547ff8cb290cca0cff034601a40655091cf44330333d0cd286680335033d81ad40d17097a814c114760a37048d259f01e5e88da395904864292a18e91ffc8fff0332019e40d1406a406b38c8a125ea0ce6433a233a953c68cce03350335c14760a37028f034681a4c0d5f048d259f00c848f2f4b58a236833e60c9608638c3a848723ffc0ce40676121a2118120de0b3e0783a227808a01a340c69a28bc0d7c04964797a1b502c888b7a02552239c090288da023710de87ffb27c8292a3ffc64180f8645fd0c8bd15f404ae07ff23ffc15fe07c858daa2cf8168e05a607cd2c9d41e3ca9d1435f0367c0da806e0038d32208292a3ffc648686be06cf88c301ffe0f074487218e91ffe0a2f0b22212591e5e8caa02500237c6492325608e781215426c23c4033b233b90c8486650667031380cf2c6e20c7486644667a85010cca06680433010b81176067c06b5043795098190a0d20a0e8463d05254477828dc23ae241a0a4a85c5463b23ffc0db20e1b038908bf82c4c84d9479fa13040a1408ef051b8c8c10c580c6e4328a23e94f5052587ff8c89c1e3ca9c10877845f823c011cf53c129d1435f0367c0da806e0038d03ffc1e0e890e451785911639c0496461502de808b20cbb43188276d09dc84aa44dd8265809b488ff46d7a35dc366414951ffc8fff18e9a297c25ea8d6746b5219940cd00ccf08ed816005192a9c942d08a7451e0e8f9a435f01c698e742edd14dc12190b88863a424d0326c111c8c0f45db13fa94551c4c966ca243c125e2cda52350ffe461da306c0802b1de427722268e4d4118108c2889e0443810051ffc861e461da1810183604e14277220e975acc740292c21bd361c14951ffe0762425731cc87ffb1cd98e5964482d107628437aaad831831b687ff8c6d43e44c70c7ff414951ffc8aff02572a21857fa95a84f3a30082e2a8d48159c8566426ca2a5d1a9c28a85adc3ffc797c3ffd4f0c1a281a345ac60b78ac2e635c1fb4050d8a6101ffe0bfa14f0b1918713a38a91aee06be06ef035ec1c1c864e121c894f08fd090e463b2c6110a220512066382fe81436298418c8a14e58c3c14950f388c6a451b823bc140c8bcb059b213182aa4c5fd1bbc86f14379235dc1afe06c10382838981b6c62fe405e864a178e09be1dfd3182429ca0e698c00827506bc14e90734100562b08ace42b3235dc0a980daf0415210b026cc31d91ffe0c8f032403ea962d88a760537814e441e4840a198ec59a0b40228210cda57187ff215f94ed42fe98b241680c9ac8afd8b0c3ff90afca9d253b0aad40de105c0453b0b7f98ad070197228c54906bc35dc1aec7c0a1aec07053ee30ffe42bf294f833b2a6ac677c14e506d435dc37a416b8152c15c616de86561ffc8afa057fae4d827a0e7e871521af98a0431d9311ec5020b888ffe42e314f782432243ca35435ec3e04a50e080096d60b8904220991040042432c49108140464023281198122c074503a903aa81d2c873a42d10a4e928025e420e028e0646bb81af80e0a0e2703891bdc8292a3ff95ecc86be036301b700dbc06ea06ff038181c2c0e2a038d0bfb10e2087114713235dc1af40d7f06bb01b580df80705038401b6860748be7187a238d80e8c0749075381d581d2e937a435221a991a9e866503340335c0ce40cf6066b016081d3484f2533530f142870393d81bcc3551c9c0f4707ad81ec01e9c875c49bd21a911a9e8665066b819c81a560cd608ed814951ffc84f20257011815cea040043d4253550b440a8702120abe982e8c1ac61760c76445b0c30060300b6f02e0ac30c13740781586282d99322206523221160c0c540a77863b2a5c952d84b320ad49e8a0b888b9f45f7a7b04352414950b88863a47ff22fac613a85ce061f818840ec884f202c10c0601f2c8b6f0543816880b8285aa058d21a791a7c878643328333839080664033c8339821861e460a4a85c4431d23ff909e4307d45cd82ff817fe0600030083b1910de04ae02c10c0600f92b01a05b782a1c0b8285aa03c226a5d26069c84069b211181e3e866509cb1a2e980d2db1983d83aed7be410010a4a85c44437812b860e68a7a053d9f3d89bd24e34543e2a7142c101e0960300b6f3909040042432102410fe07340737039690e38937a4352219940ce4052557d90ffe8200212191ffc89df04f3813d028408beb02fa0c12d0812087f039a039b80e38916a49bd245dc33941e180800852542e22c10114f40a7b029f029f81eec080e5cef078414d284e31538c335c19ac10db536b2993181a214380f4a07b217bd8f4f8292a3ff95ee404f202e22c0b50b9cba4a080085c45812a29e814f60f67475da21bcf9eca4e9603aa80f180f8be585fb23afa1e9c886f0eb9301a180ca42447a74ba307c3cbe594c8c10050b8a8c7647ff2185834008b6f170f032180c6005c154d422d7c148e0cbb4577015d8184e12d6459da175911f4047c02c901644105484ce04bf026b9179484f418350d67435a235a90cca0cce0334034180d0406a604d32134928d02e2409930c7657b98bf4c1e9e0e5a07b381f141f0e0f4e075f2bf600c928525463b23ff909e42fd945f38bda031cca009735c18c00c708be713d1246614a8410010b88afc0453d029ec0a7c0a7e039503d1c0f4a0f7607bd820380b900b97075da14951ffc84f25ced04004243214951ffcafb1443f81cd01cdc299349bd21c710d4886650339013c88b5414955f36850e07ad81ec00eb885a2149d22f9c26f4863843522353d18ce0665066b83cdd0ce40676066b0142823b6b8de5f128be717538bdec5274852547ff2ba3009e405a25ef905c4431d246605f168bfe05ff98fd82d1046043ad414950b88863a47ff218e10c72863003128bdf50c42062202792f3b97bdaf7494d29c428292a3ff91ebc1c9042790279c271a1e2a5ed231da1c6c074603a483a9c0eac0e974292a3ff909e429a5389b06494328130d97840d4f8292a3ff91af606d9070701c4809e404004292a17110b8aaeb445f386b240c70863943190319c0c4a05d64873818a4178e2f44453d029f81ece8f3a43ca214201d76886f02571a55846f9a538292a17110c74af364310818880c800e6e03e2a1e690ec8886f025701689696c12190a4a863a578aa19040e680c7a07c3a1e810f3085080763221bc095c05a2046f8121548688cee4677a1994199c06680332034e81a7c06a20673890a00b0c058e4230a24d8bb8c14955e0c8e3603a303a5d1d0e874249bd214201cec8d4f42d10237c19ae1a76431f04864292a18e95d8c937a435221a991a9c8d4f4332819a00cd40cd70337019c80cec068c034f033d81a760cd602c30bba1143c0510079ba3c990a10075c446f89f697702216c1576055c17710476d7504391d34b0ba82221e2edd14cd1c4288f004e3453342ed814e8aa71820021005090c938d08b52a66808c2aa7144f3826b90852082a441582059111c8846049781688bc8424391e9e1ae64713a35dc1b7406fe038089e890ad428e303c0a2dbc0b828b66424f028bc270c10a44154a64c5d3c885b175583d9c0f8a0f8707a70a00875f47bf45d4c2ea543ab01ec9748c3a9d747cba890e8c28021ced086f03ae0a744271e1d6a5d2c8749075381d581d2e8e7642d10160917bcba185d1e2e8b43d901f15527485a20ec90f5e07c3aa4e90b443b1a5322ae6f149d242440b44a5de080085c4453d029ec0a7c0a7e07a381e941eec0f7b040701720172e0f67573a0abf875da12b94e5415a946c434ad0cca067902c104b2cfaf414380f6428f902c107a9874b299184872389d1c568d77036081c040da24a6a0b62090e50c22842c41080701438121c11092c8d7706bd01b0416ec052206d3836dc1c4e071806f5038b81bae11c2095520b21d3506be10812585820022059111c084708bd12e555351f95453b07d7508141a911a9e8665066b819d819ac04004292a12b832449ac3090b052547ff213c8095c9d923e04a56e5c5e422a17f4278f3e0506ce46cfa1b451aee06be036081c401c1c0e2b35cd0d7b52870a1b45a7040042e222138098a0abf45dd8b9f838d0a5b0f8f417110c74ad3b45cd02fec17fe060003bc03d780f7807d105c70172818f4063e03e4a26780a4a8cc7050d8168850d68be716f883c7d5bf0145142940296c486886650332019e4291c90c3446f116d86ad2357d0cca0cd70332019e419d4430e0a4a84e204f38b6c513f40a3f02650b6d01f36a32b0200214954868a82c10cd885000cca1451433c81a280d380d3a069f835180d640d67052b85b512cf80c5e0677233bd199c0668066f01a001a340d3e035101ac419ce04604230ab6e55b762dbd0b9b21620244e0ab6040b2616cb96418a10b1813e60800882f097922904a03a18a111b6106c21ef0b4606338591554d414950f40850a121a219940cc80679034081a281a3606b213bd851450a500a5716af227ad11be1c8c48b8a33b919de8678444f033380cd0066a0673834bc0f08ad8d16c78281911d4a5ae080088472a27062e45950b6190b2c0abe458b0489d4714243918ecad50569e21c410e2287124713218941aee0d7a035f035fc1aec06cc03670369c1b7c07050713838b80dd406da1539242285ace85220523012590c928c162d8104014487229dd145e230b024b226b916ec0429448b040056a9a18b9420a88ef0677a5e3533d4866804238339c8b548cc10a0084762a270400446f8723122e28cee4677a33380cd00ce7169e218940c728c6e45a3018b01f3694074b63a41b0108e5402450ea38a0b88863a567ca30fc0c400621077b81ec81efc0fa607d783e59198e0a1b5a350525450b8237c4868a2870242a45c50cca0cee4ab42333814540d1a13ed05a50e8b8aa69211406be0caf21898292ab459167c2341465d0525554d21af81c1c07120832016880c72863856810422843089af40380a3e791aee2290471381428325e1e8a0a4a86d14360838ac35b6192f07cf21e890a148a42080084864292a4e3459ae8528052b8296c25ea9c4154f18359d0d688d6a46b5a11850cca0cce03340335c0cdc0676033881a9819ee137a14ca0b365121e092f04552211949f4100155b0121a54e02bbc5665a14e814dc2cd044f3879084f383c5c0ed00f1a56402a9995e4a10050a4a8cc71652a1e980f700f7a0207010441e2e887b46c32361d0d888d7706bd01af80d9c0e27036901ba81c0c2abe4845084dc167c0f6e5361a4de9448486a443532283c0a140a170332819a15a5cb2690b4426c349bd21a911a9e8665066b819d819ac27d30f332c9659190a171e4f0d7706d789ae82d109b0d26f486a446a7a199419ae0676066b09f4c793cb1b858a605a21361a4de90d488d4f43328335c0cec0cd613e98f0f824323ff9167c0b461361a3c6d26f48beb02fa01a9126ec866504878236c0ce406761010a23b8241410050b8a896e04b783ba810360410043da36190d8886c546bb81af80d8206ce07030aaf91b6c108a109b82cf81dcea6c345f384de944848a0f135d090e4292a31d958628b4f02d4016a414362c44459f02d184d8687cc49bd28b991214171516fe87014381238191aee0d7a035f01bd80e0a0dea0389041900c72863848b00175921ce0bc60ae1052547ff2afc5167c26c345f384de917d606a446a7a199419ae0672033b0356848688cd6023029f4c141e050a044f0aff81df68792463b23ff9147e04ca1605235dc1b7c0e2702772306c18540c3a4324a1928fe1c10051b0c0daf0374026b914ee883a025f028bc0a30087b498b22e48533814d821148d9f4368a1af80d820e0e071581e49099422de2c811f7d08030525554d21af81c1c071208320286c0c72863842d109b0d26f486a446a7a199419ae0672033b090d119ac046153e981428110e2bce429b042290d9c86d146bb81b040de8071607158ac283c9486110e028d770713864bc3c9416884d86937a43522353d0cca0cd7033b033583f7827d30f2d09ae488e210295d481dc81ed607ca078d2279c0a4a8cc715d6a2cf8168c26c347c724de945f2890a143618d34d1a01af953bc10050b8aab721593225b812de0edb077501de40ed08cc704f38ae5c557c86be036c8aab517ce26be0a4a8b3e05a309b0d1dce8be709bd289090d4886a6450781428142e06650334013690ce406760695833d81b5e86d8436ca118108c28d7706bd01af8113c0887036701bd81c4e06d206f501ba81c0cabe6080285c542a0015040a8407a603dc03de808220f1751f18331c0a4aab44459f02d184d86ab3747b724de91b5e86d8436ca89090d4886a646bb835e80d7c0a0f02850285c0cca066803670389c0da406ea0703019c80cec0cf6023021185113c088755dd2abe435f0366c0db20dfb159ba16841edca2a94e49aacb118ce045911f705255361a2f9c26f486a443328286c486884d942850132879dc243945529c9350d4a319c129e23ee0a4aaad9459f09b0d17ce137a435221a991a9e866503340335c0ce406760695890d119ec0cd60230211854fa60a0f028502278110e07991570ab0486150cbb82e2a31d918cc063102eb2a104324c3c3d13ce2317435f0367c1b4c06ea06f5837bc1c0c0e2a06638243918ecaaee45a7816a00b52057942b8a2a7c150c2afa21142aeb451f879282432243914eea1ea024b24b59094008e7048d224bcbc84243918ec8a2703c521e7113ce29d1518fa2f8850daad3848d22239128c082e527d06be557d0cc70292a31d955788c8f032401e4113ce2abe435f01b640b4426c345f384de909b286a44265019940f42850a4869090e46cfaa278487231d9553218d3435f01b780dc00e06154e2aa810a22051205138aab026f405a24d870ffe4352219940ce40d5a023021185113c088704eda3bf91836791e121c8c7650810a9e137fc1e280f1c2102415b0525429c8279c0f14078e1056a861132bc06be0380a41900e240d770d7a018e50c708e27078da1688325e29374a46878894d28a88517ce06384388238991aee0d7f038281b695364a9bc78d42d3c5c3c1ea41f1e108a3c4929fc0a4b05820f9510644ee705821e3529fa529f138d4f4507c442c207ca94718136954c42a6705830781949c85c58230a1181088c044540db0b060f8905c5463b23118188e062403230323853fc2a571e1d2a2f1f2f0525551283e5d54928a5b097aa359d1ad4866503340333c239e2434459f2a2f9517a2cf8198e0b4e05a301f191f3e886f1361a149517ce137a463721a911a9e948743882199419ae050a06bb819d819ac0f4646bb0371d17a42439198e0c6f438821c491aee06be0367038184204423a534a07c645a7013d150b47084239e9e860d4886a646a7a19940cd00cd70339033d819aca7fe08028cc70637a2fe80e208e2646bb835fc1aec06da0378a98a8292a14a014ae0a5b097aaa78c1ad48d6b43340335c199e0cf708e79dad82c10a7dc7cbc21b80a18818626f48d4f481629b594d2a9f182432a78848d45b6c200c2a5c2eb47fb138142c183e34171531f816a809b505c442ed0176027e428191a36868e4332833380d2006b42a1715110a4b0446342104f41e0f0400483781181212a845040310d7a0e0d2994549b156c82c0a0fa8292aa1614f5ca37a0a4a8a2a083615c484f3a1498292a3ff9197c0cbf052d8297d44941608faf43ffc0fa80fab03a804e3478f43ffc0fa80fab534b0fff07d5843d078f43c691f2c137a435221a990cca06680339033d8861c1a910d4c86650334019c819ec12cb533305c4431d21800567c19940cd006ae4eeb090e46cf838194c84a5d926f486a443532353d0cca0668066b819c819ec0cd6086da5bc82302642808a28086526c10db14998ffe839a039b8df843d3949a44a942e0c367c1c0c0e2a42370d7706bb182285672159909b284da4216020fc415417151aec86c04c38235dc0d820dde0707864e4159c8566454b817c02eb4710951f29c2121b70b3f0ec129610b89090e46cf81ba81bfc0e060c8a849686151bda823b291a82002171117ac0bda026285cbc2e3e0abf441b0816833225cbd29ca866505eb1490866382c194ac470842ad8a3e64b0a9f66035f01bc01c1c8d4237820b06050da70e940128f994670a4d8239ea4c2090c8525431d214981476051e048d27bf8321469e826d41b641c1c162651a91a7a8ab625bc8d020525887188aa8c32aa0d84d34331d49bc25ec097c646a116ca0ce0b88a7921ffd28f94f45290e146709e34080085c447ff28fcc08c084510453080845234866506ad030ed2e148c1e035a235ad173e8cce066b870d00ce20cf751f504004332019c00cf2a3ea080084864230a41b0105e091a427e2580433cc10010a4a8ffe465f8297c25ea98c711f98359d0d688d6b43328333819ae06720338833dc08c0845104530967440b41495384228ee452f84bd51ace8d6b43328335c0ce40cf73b5b063a47ff29e8525968679467ba68f40cca0cd706ad035acb7e42c18a1041a001a3457121ffc861209d10a5a0284a8c78292a296c14be288e51ad05820f5115c311550525452f84bd51ace8d6a4332819a0199ea3260ce48cea43328335c1abe9dd60ce40d2b5129040042e223ff940fc1c4c4dc80a2511a568696469721a612e3e86650667019a019ae0681035201a000d5c0686030f2a2b10b8c05dc0268a211c264c17112ab66226080085c447ff219e50cf48cf6467ba1994199c0668066b834ac1ab40d2a0353035ac0ac0a7fc0a24830ed0bd404241555056154200560831d280c441ec203d0c8504004243212204ec48f4e42b50a1ed0cca0664141eaa1d50d08868643340335c19ce06980230a10602b0c19b80ce40d0606958118530f8223a0800a83d440b21a110d0c8668066b8339c0d30568209e81e120b88863a47ff22ff817fe0752030e235690d5c8d5f4aee219940cd00cd7021a019e41a5c0cea0ba6856188c0810e0418c12cb0e11280c4407a4bd613ce3c6a45701fb0515a23058acf414950a2c46360a4a8a3e05b5094e853f8150040c41ed2113605b10517893f82d8223d8200211854c141182080089a642692a0d919ce866806971af6820021185419011821436a09e0c749864505b063a480c8901518b4190a0d20a0e84edb0d56181f11cf498c12f58200212194eb08afa13ffa216c502c8465023302338119e0917039e01d200ea40eaa040319f194078a0490eb8886f255b280643b2221bcc72c14950b88863a47ff22ff817fe0ec6427908a4c8e7c14951ffc84f213c1a473d10de1c214f45052547ff213c93fdc8ae82e241001090ca7f2423281198122e0752075506690c72414950c74a7cf13db219000ec884ae0292a9f990cc8866511a0a4348c72a14950b040f96521408d040800a4344242a12110cca2744433c8339d4cb40668040b234b8084c15820a4a8a170fd707c50e46414950b88863a47ff22ff817fe0641076321871095c0d5a46afa199419ae0664033c833a84ef69dad052d8285c4f48974d246312f548f8a4348292a9e3914b40a5b13c1a9e99160c05824ec50ffe4332233590cca0cd70695835681a9e62a64d8627a14f450f2b42c2079685831380831d23ff9384227954332819c81ab41dad430f233dd347a0c0e23d9067906b3a43a85830770866b25cbd38688b06469261c24f009e0e25968679467b233dd0cca0668066b835680d4c0d6b2e1f1c42458308a7075f41495095c0582058309d893b041ab91abe8668066b833bc19d49d921ffca0ca187707104713235dc1afe0705036d2300834821a491a4c86650334019a80cc80cef033a012114e8812161e9c9d8f0f5124344332819900cf20d67097a890e848761f02471e27534e3306be070701c48cba412190a4a863a47ff2287c0a20074403d203d6c0f600488024501d7109e404ae4e8104004230a1181105c4a5e1ffca70e07a72160010de218603d426578415a86be03890149520c80639431c218b0399005c5539281e2513ce2723079ba3198099405d645e3a36f939003cdd466088ef0d7707aa82e2a319c18cc13e742eb22eb8e7dc1940f1bc1001090ca70b4232811980e900752075501ce94e1a0e964a5ca6b087ff21600e5cc14954d36852c052d0296c4dc20764076301d7937b49bfd0d7c0d7b4c7906ea0703044a5170c890e463b276c122908cba2c1b261307ff23af90b00229a4ac7081100eb4852552dd2279c10b61c364c4ba227818360eb6428403add147e04ca09dd0525450b89abc0f349b7209e81e1a080285c55369a29fc0a8007bc136181ed14774818a1ffca6ce531d83e1d0b00635a4d8623910795a7c08486c9981506b82fe809e806be1318a3e18200212191ffc85800e262563c3720199c09eb21185121e106c049788ac42f208846040b222a931de199a3e049aba10b69a823302955805fd02b390acc86be0703038a822528b86497121c411aee070546b7086f134e21ed147748fa24b403cae0a4a85c4431d23ff94ca28c3f0310018841efc07644279012b84cf8885b08e7a21bc0ccc87c5466701a8033028bfa0aac07f800d7c056647cf23818153e0b2f45b38b8687ff299cd4b0a8aff02c001af81f2c87c546bda0ae921a219940cc80679069f88e444cc007c54f8102fe82ab020d702b327f801f2c8a9f07cf290a04662166a4cbc1c921f2d195e083208a4035dc3e7a090c922708c6247310ac289460697224690cd05c420a4a85c4431d23ff94c4a8bfe05ff81ef01d8c84f20257098c04c86263b1f0f0ffe42c0018710d5c95dc43340489caeec7c08f8248e44486c8bfa0aac07c0809e809e710560658147d43c7e47ae8ec61ffc885b08e7a21bc0cc88f8743328835c1ab407c9457f861c8292a3ff94b66075e02790982514be12f546b3a35a90cca06680339034ac199e25bb130883af929721f024b75040047ff216003882846142b0a1581083071a21ffca5bb04cf096e947221f02075f216002b1e229a4e2626e400eb4995e1022082b5113c09e7083201af82a5006ee070f81c480c72863843160625d183625c812f1a199119ac973d43328335c1a560d4f2e2b04004200a1715102c882b0547020a90ac284290695a70b846de84ee433282f1c146c0a3f0338019e40d020d1b02eb23add115492cb05e5868e0b87410050b8a84200415220e841081aee04d7217c40994055911200c6a89659dad842d896150d7c19810c69a3af913ce158f0eb5259e442d821bc4b5aa3e852cf86f092c2a1af83302142031a7040146bd81b640de00e0e0ddb820a946a421ad09b11981435f258588cc2580824323ff9123484440836211790afc22aa080086a443532353d431e866503340335c0ce40676067b03358090888164243211d049f4246a121c8d9f07031af2870701c48840c1495095c24e0519508c3c4ae020f6121a28318364820610332880f40cc8243a127aa550824323ff90afc0aff127a89541291623144242295702322a2a30334051dc19be0ce7046d82469111c094608bd0400424321064105c046c04d3255241234868444a3019a019ce117a080084864292a17110c748ffe528c219d919dc8cef433c21994199c06680335019900ce0068103520355c19bc068006ab0339c0d2406850d228269909a4a500129321008105e12b10264a117917ac08aa461ba1290181e8c9b0a61040042e2218e91ffc881644bd21314108e05dc022f230dd111c8c264657950a820021711090a84845283a19910ccc86650667033fc1a0c068204d321349083204250a51a29282002768d0d0886680673893e811bc8dda08008486421282059105e1d4908bd04004243224bc08d8129708bd040042432803849cc048542422236808dc2150040b243790cc8894604a381994a84419d90cf086650335019900d0a641a080285c547ff28fe8498e8a7f02a0093510b0007b4503124b94f12490d10cca0664033c8359c25ea243a07b5a82b50d7c06f01031090ec3da43ff9493a958f126122bfd1d3414950c748ffe51c8890d8493e87c0518f08f1032bc20ad50c224bd420c806be0380a6bb80e240d7703e0a18e10c728e27046f818b0325e048543cf219d9146e0665080c819e40c848611480b2391121b0f2b87ff28e44486c244e42c00843932bc20ad50c2241900d7c07014d7701c481aee07c1431c218e51c4e219b109b018b00c4a192f03cf223bc090886764677233bd0cca0cce0334019e40d020d1b069f8359c0d000d1a069f035b80d240f2b446f89170080085c4431d23ff9186ea463080c828190c848bd604c7a32b91fe412190a4a863a429301470147423fb123504004292a17110c748ffe4617890150a4c0a3a027e219090bb81749441b04bc921a219940cc8067903520359c25ea243a121d81f011e56995e1056a8c7820c806be0389018e50c4a908a333872160c748ffe4ed6a6e4c99847c08374e7c12080084864339019d808c284604242a1211125e082e04230251886f419d919de86650334019e419ce76b6090c8525431d23ff911be0485433b233b919de86650667019a00ce00679066f0349c1a7c06a2067381ab808c28460430f230ed2e1420d14487812904208223a090c8525431d214c120320a2a03212246916d469ca109c2cda3120190a47c4a3e14ac788fd509e81e0247dc9f9447df0ffe42bf0229c22fc11823e04508209e823910f81084391ccc8f5c0d7c8ec6080285c5453f81500158e1ed213ce3c5e47c009e7472504e20ac788f0d47a004f404d588e4447aea0ac2841040151cca84392ab00ace42b3220fcc11410050b8a8a7f02a0010380ba407b44563a13d01bbe84c046bd0dab908b8d678200a17154724958f11db229fc0a8007b44563a2fe81bbc86f04a9286f191d8a1af80de0196028411f2b43090e060715044a5415a0b86427a08e904732a10e45fd054a026c443bc22fc769e09e8239104d504b890e208e2646bb835fc0e0a06f111ca843d021de117e0ed68782908722b3946b6159a09e83bea0d809531295704014292a17151ffc896e04b781cf01db40778077b8206c08200758427908dd446f8953344f38563c3b448de910de54ce26529533436ca82dd152c854040b4216c46dc0770443da8a95416e1b122a5026ba17f4152804d7213d07674279d17c414951ffc8c0e051598918d2185c485672159946be883f02f21f678200a8d64135e842c1055040151a885c582e2a8d48159c856644d7a2a680be4175a313017160aac653e080285c550ca264e40aac0aae0cb50ace83191fcd86bda1af83b609148452316148c9c146b8292a285c3cd435d91af686c046bb81af80d82071007150383c20c806394c97863887ff22bf8e1bc8a1ca51c71f0242c12113a301406168c076451480f9e850b879886ad21ab90cca06680332219f8292a29380a18050a04e7a4b0026441af837041a410d2486650334019900cf20cef39190d7b036c838391804863d0c8c17150ba00bc7026709ae90dc85258292a3ffc142e3cbe134e09bb13af090e42580257824b41af81c547ed20d7c06e00b22230a8277413653954136a1af606d9070706205323e5bee142e1e5a147e4bba1c6c229c1d350a170e8504004200a8bac105484200266020590a0c88de34f904004415883ec102c88ee333f0a171e5d22e01c4f0401421408b5936044b5a1aee0701430905c5463b231ac0c620c66090aa19250c10175a0802842802148a0e84f50862139fe0b46452b04281055072142e2a31d9458a06495161817590b740c2715ed05b0060b0ae68305012f84dfc335c183c51564118243a13d40a1b053ba59210c941581384c6ff2080285c5441d863fc2a74439c22ba449a145e137a080085c447ff22bec385c223b0e1986ff42b0410050b8a854002a1130c838f086183b9410010d488d4f43328335c1a0c0cd6231d227a1ffd08d70b210ffe513d0ebf82e2a1c140e1287ba1436228144f31cfd0c39097a42e304c9820028500450e0816447702a980b348d3f511b06a0846f02a38163c9a534915069e90d221e7821c88895118c14950c748ffe42982145894542bf8e74c10052d4416a70d15084e91b1e86c84364a1b2943840d7706bd01af81afe0d76036601b380dc20dc706e701bd80e0a0e17038701c600da406e60389037584446082a44558243944a4a128444b02b78919428fc282c6938298410050b8aa246483205bed133604cc042b010b00baca1f04c652238850d9881847f84aa86db836f9087c1495291069e60b740c2a15ef0bc718af11d103040ae787ff22bec385c850e18d40bc718dd06650667019d80cf48416261e367e0b8a9646443b835d91af686c046bb81af80d820d8f037601bd10e5c1c052c8e5a76080285c5463b2205c089221fd5108029dd43e0a1ea023f222b816ec05c242d80192523a805d648cb16fb8200a24390b8a8c76429001484092c847e0324a16c425a0883e04f70482d193e060802eb2319831cc31ba121c88ff10f8214c443e804964b7ca2dd80b60170a121c891b02d884bec292429dd43d4480217cc175a2936a1400a518f3e8487216c412764b42090c852542e223ff92322948b0334033d80d2406ae08f001211090a88eb0e3e224690cc88cd6424c0199419ae053046830353c09a489a644c301390b454367c1c1e10640d612870c2240a15542f0854e90ab890e8457886f02d7e96a2035f035ed0a3c591910ee216743030a5f097aa359d1ad486650334019d81a0c0ccf3b470aab43530bfa050d86388216056685b7884dd155671da16de1702426f07050bad0b6f0555859e8292a85bd14ac095a0d47147a833c833bc0d0811e03b470d5a4357219940cd006790677a1058555857985a719508c9c9f6d850d98d18a45851dc91441a910d4c86650334019d819ec48a20e247efa32bc1064352d0ffe457f1d8d848722e1d2c44821a121c8c7646bb235ed1aee06be06c78367c0db80e2a023126f6c112c04dc024b2693516ec0c2a2dd9040042432522c0908848544758106408d8808a0802870150b1235dc0850435a121c87014703a35dc1afe06ce036501189112c049642911200844b02b7c919422580b6212e6423122bbc2e141001090c8425023a01349123493251a0d0d7b036c838382df690640e5504d987ff22bec0aa215820cc88ccf4332819a00cec0cf6420b08c74463222acb4ac2d18847c1001090c8525452f84bd51ace8d6a46b5a19940cd00cd7033b0333c19ee47aa08028ffe430b0286c20c816fb426ca72a81336042c0e56a15e90b7430ae121c8c7645a316668e3e048486b5235ad0cca0668066b819d8199e0cf7391904dc13af0ffe42c002bfc3e041b452c4486c10715900783e0a3af923c0650a0a608c9b27f5090e463b2367c1c0c108a45a7816a05bfc237c79b41005159c856642a6182288bf043bc4140202a2b8506be05fd010051af606d90378013650acc8ace421618998332819908e7c243918eca0da45a7816a041ba209d42e0214e1057c29d814de20af16ff20d745378828884541715415aa0ac435f017e80bf84a92090c85c4448d268410888173245db854a83520359cb85420bc108e205a0cf28cf6467ba19940cd00cd7068303568199e06a606b583ff925ea0c3b505b061e835f20ad82e2255252ab861960d7c0e0607150401cb0dc7c1470341bc1032c38a9051c7f5d3f2810074713a38a91aee06be06ef03838fb6c401cf9841b393fd0367e2ad88cd64ab490f48487231d9169e05a8077501f481f4e0f8f42e0a16100e028e0646bb81af81aec070503781f7186bb235ed1aee06be03808367c847442305c341d7903e41bd91bdc8d7706bd01c040e28586e22fc207408c12076473b01d601d7e8e3a1035908a873b01d610374121920de045010108517c21de80921c7480ba114c045121bd06ce46cfa35dc0d7c0dde06bd83838fb8c1af80de00bfa158d040042e223ff94062202b0230a1181407a08a602288808428be204c460f05c29173e94e50357220590cd006842563040047ff230ed2e5e06ae440b219a0105e599e1b7c8dbf46bb835e80e020d9e038a1b0486b3a1ad11ad486650667019a019fe0d0603410333c0d4c145f3b4906724d949b24827a0efe875fa657832727fba08c084864837811404042145f0a3b8495520d8246a2a92246a0800848643532353d0cd00cd7067b033581234906c102d05c447ff28015401c0b9f42f30237c187491c3090b06a443532353d0cca0668066b819d819ec0cd639190525431d23ff925f8937a435221a990cca06680337019c80d20069e0350835681ad40461461d21909195e05304515173387ff87628fca9fd7829c014e8200e8e274715235dc0d7c0dde3e07042c0acb090e46cf8381832c62e1e121c95580cb021af81b3e0e0605c3216e00b726bbe0b08195e0f9827e500d7c06f03edb0c76431ca18e10c544b7a1aec8d7b4360261e11aee06be036081c401c540e0f35cb137a48ff86a48324a7ed03172175a0b5c1a7b382905a20f810a1b0f81235d91aee0e1a03880315c31cc31d90cc406600c9306be30d10b8748830ae782002121509089c894423058a033cc5be831c416880b401f0611be048544fba5808677416847734100128be9b2403522353d08c08665066b819d819ac129709031f0246bda494d0d7c0d9f0715065dc894c7df02e2c14950c748c0f4b1d235590cca0cce06b381a44aad43ff90c3c933006ada1185199c0cde111d041c08e50aab05b782b1916768a9734830401454b02b1915560aae0897129c82e2a7c0831307db6189c190a080285c5456721599152e054c0cba85d68487235ed24a686be05bb0367c3c6e988c092d1f271ed506be06bd9f0284552271c09cc04e52bdd1f3b1ecf0486449b024bc58dc12190a4a863a48f2822983e4c891a428b03258125e1d640269214c1134c84c944fd827d84bd47ca81ed49f3507b3a3aed0a4a84ae0f6101688157c8d2f4335019e0f8dc10050b081f30435f035ecf6ec367c1c0c0e2a0d8191298d6d9db6887d192f8292a7c9d095c3aee3ca07c660c748ffe45f7076d51a56971f433281840b14c31d91c0c0e2a2bd30485446f87948f8522cf8169c0f674f7e9efc8243219e50cf486650667019c80cec067102302752424247c05160c1db40f81078910d7c06f00ddb96268f6e840187b3a26783dfa7bd616b4327a10de3aee1ece8abe4697219a0168c0ce70b7f943c82ba07ba525ea8d6746b5a199419ae0d2b067b87ba83ca23d9e160c78da08029eb307b3a2fe8160c14ab075da7b6d19541db0435f0634d10ec087a105504864f600118108c284460f6107b290cca0679069f824693c3884a504a3019283c4486be3c6f0ffe4348034d80d500d5a0f3e02fbc2dd678723c9014960cca1aa20c748ffe43392339d19d4866503340335c1ace06a906af8190917de5bae0ab41e4a0243214950c748ffe4f3a07a550ce48ce6433a233a90cca0cce03350335c0cf20d5706b3834dc1a4c0d5f03212303818748adb42b623099088c064e251904864292a18e91ffc84604230a11183cd48665033c8355c1ace1da7048d230980c8484a40607030e91ab68d5e4667019a81a6e0d263b5f063a433d233dd199c0cd70356035ac3b84190a0c748caa063b8795008c08461422303bfd3cd2866506959e518243219e40d020d1b0eec868301234898f04a3079550d7c0e0e0389041900c709e4b0316050f1140c0c671e751e452c890ce74334034b83c962afa09e83bfe0e028e0646bb81af8e4b4168875dc14951d768a170f2904e043020c3a8243219e41a7e1da7048d23c59128c04a50d23a28fc16de0f3a43db2316859bc4be863b412191ace86b44332833380ce406710350011813b4e08aa44a3012941dfe8f1644f3078890d7c0e06094c1db08707061a132721aee031602cdc3db412190a4a863a4eec83c593c06064246b3a1ad10cca0cce0339019d81a3e069003388118108c288aa425202518088c05304240a237c517432a83bf89939470723bfd0d7c09e63b6104864487277a0123484a00efa21af81b3e6bbe1c1c18684d77018b00f6c88eb05b502cdd1a7e8665033b076e024241219088c046146732339d199c0668069b833bc15b485aa024c844a5090a86be3b7104864292a18e93b4e86724673219d10cca0cce0335034381ace0d370693019090a3c053044db05ae508a4091a4223024dc56d414950c748ffe463b830380ad88c3a43270309909cc14c21c1c1aee02d007b68aa58ffe86bda494d0d7c05ba0d27914882b62193829841001090c84604230a1114088c5592090c906f087d84618ece09a68c9c07678269428680e4c9a451c751d94134d0585364f040042e221185323219060d11220bc0b8c25ea080084844242a10940832205a1dae0f4739d304004292a17111ffc9d60453d029ec14fc0e8f07a3820380b9005614695a1a591a5c86650667019a00cf20d67069f01ac419ce06ae097a813c80c748ffe4951a30380c84903909658118515ae1d654292a3aed142e73aa3a1c3aee0a4a8509050b01324e7e410010b889ce9473b83b5c080c05cc0292a3ff909e41d480e9723abd142e1da609940a3f053ba1ba10dd48d77035f01c140db24242128c22aa090c852547ff232f814be12f546b3a1ad11ad6866506670335c0ce40d2b06ad01ab019ee0461423021585088c0ad6048d21871114c106f184d0eaf4292a3ff9095c1d1e0767a7495181c1cb63439048647ff2187926600d5a493f041bca58c1388150e743a1dac88ef0242260f922c219da0d9c8d9f4368a35dc0d7c06c10388038381c567052090c863a47ff215852318923148e6234ad2e3e8c0e04a3019940ce00d670c7d88aa8e5721694e4bc47dc6ad425e8268c34ad0d2c8d2e4332833380cd00664033c81a901aac0ce7035704200830c62002dde88c64457158c83140b1a8243214950c748ffe4e5fa2878143e074402791cdf827a077e8292a1d7110de04ae0e6ca296ce6541001386e8d2b4697234bd0cca066803350199019ce067808b52118509088445252f05254e63a285c793414950a6086904349219940cd0066406971c0482002121938e88465023301ce90a4a8ffe427919d18332834ace1bc31d916bc18b24324a14c4196e276e0b4a6a52246815e609f299f3097904014d2b85c5877f21005160e08af04632363d0d908d7706bd035d81b7c0dbb04eba7264132c20aa12f6044809bd12ac2c8d0705071381c48e0a42dbc2cf42a1c38b21586121c8c7642888144853bc1211391212160994680608008486446d011b88f9c71e0242431d9348e85c146430291835062d9a0c6005b8167704004243223b88f7c47b440b41001389e121a0af090f90ded04004292a3ff909e41c21086d8719c38241c4c42b0a15810a8a0424102d0525452f84bd51ace8d6b43328335c0ce40d2b067b811850ac084460222911b8200212191a568d2f4332819a80cc80679033c01211090a944b23e905821d350ffe4e1b24b2d0cf28cf64332819a01a560d5a035318a982c10ebf8292a297c25ea8d6746b5219940cd0067206678436c23042a1c2b0c6e40230419e848d470c47ff43ff9385e98c74302973d88ed9c268695a34b92e3e8665033401a901ace06ae2e15040042b0a1581151e4ba63636707a1ffc973d46071c1b82e226c4035fe2e7e0c748ffe4667a63c92e5e86680307174e82d284190d6ec17110c748ffe4695a34b92e3e8665033401a901ace06ae030f21818181c5c4a080091db02b0a15810a8805450910881682a8102f82a80b9f82e2a1b391b3e8d77035f036bc1c1c10640b7da1365097c5692080084864292a3ff91ffe04080204810f810fc087f0246038d80e3c0e4f072b01cc41ccc8e6a0737813c8debc4190d734225cdbfc16e0148c0630197705254dbd86e90379c8a5f097aa359d0cca0672117f1bcc4de59b808de3a1c7122d4886f02d11b90872d2331c14361bb3038e25f7c292c14e00a7410074713a38a91aee06be06ef05899160c05c54cdca17f00bc82b3a0ce48cea43328335c0d480d6706af8438c0e4489e70c69a2c180d7c11484d429a4f8200a216c37021b850dca8396910ec087a0415235ed0d7c0e2a080382c18143652e6372285a20e390c0e0d1406428887a3ff90ce48ce7467524cc10cca0668066b81a901a5c0d5f2e7d12f546b3a19940ce4443e167c6dfa169c396a115e118a169c0b4609f30e5a87ff2255814ec0a670537814e42114871c4367236791b3e86d1445fa35dc1af406be0360819c919ce8cea4998236bc0e2007190707038ac0cca0668066b81a901ace0cef06970357c25ea10e3061da1c89183610640da1a216c369a8b3e05a705c5472d41495210e86384d6d864bc1cbe872542d00142811de121231a685c442e2a2cf80b7c1b3705cfa2eb8176e05d648c6063f072d417150c748c7647ff22f2c0c1c05d64321219280c928720465da12f80c6c136a0cca0d6725eb19460aac06584812c19c919ce8cea4332819a019ae06a403420357cab1c17111ffc9b14030f248c50d5c8bbb256105c445db817702b2c15860b889b0c42f502f5889dc17111ffc8c3b4b8f81ab90ac0866805ed115a85c3a65dc5c341af8372c160832bc6b92080086a446a7a199419ae0d0606958335809a485604c3e148482c106578d7742e190b740b760d27849685b782e190e028e0646bb81af81c4e0712031c26b6c31cc40c932e68701435f035dc0e240e27031c26b5c31cc171518ec86300319192b82e2a31d918ac062a02eb2317c324c10051ffc84200c2d020a91874897b030204e182e2a38380e240638431ca18c8832c23b88f0c243918ec9646421c835d90d788d7b4a55a35dc1af406be05a30363c0de8070106ed837b81b3e0e2a0d518125922408b76045701709353c85b0056f019250af28c270ab305b1044b0170915cc8aef08c5090e42e1216c4092c9120445702b7857b42a1c2b6452ac2c8c102831a71a904b2322c1ca55c634d0d7c40a6090c8525435221a990cca06680348033d823c04a322ab0130432c10a2f14ef174f18750486433c833ec123488ea129d08e7333f10fa170f191f09b30d4f4a2e2335c19ac476e0c4a0769446f89f7832ca69bd243435be08008486432ca1ae10d7286ba4667019a019ae0666033d034581a3c0cfe048d223a8129c8a064240a680d108e09eb42370816846f8b1e84cb0265cc8dc237c0b440b1e4242a587069f455287ff4586063b427bc4f5c24391b3e06e0024b2148808ac276e33f685222c8905c44c9c0134934805c0e0c64175a080084d24958994887ff219e5343086650303161982002121908f00946321906ce46cfa35dc0d7c0daf03881a298332019e421b612cb32130b072d110e0e317f0ffe46752530919ae060e06af8c3b8200261952ad815cb09930b6a0229094e82002171112d4096b2c5905c447ff219e519ec86650334035680d4c5c3208008461445fa108445541001090c85254527828f81234887e043f88bf825704818292a28e8280c28fc282431d91c0c0e2a0324a2d78986c243918ec8d9f0703038a8092c92cc0b830d770e2105c44ced04f98292a3ff933b284f10297014a80a58679e0d020d1b04c789ff8b63233b9199c0680068d06774097804f90e8305014b2f978d82e221d052cc68bba13ed19d006638675433906162332419cf4c7221ce910de669233401496335619c7435f01b641c1c07120c5fa13d039f43ff91b3e0e060715044a5170c85aa0cbb81d310c0c0548058da1a79260434fa080285c546bd81b640de00e0e02eb256550bf405664557817c81054883f09b10401442d866901d2c887a043b052e4415414950e74999f4cce2296ccb44149509048a5a120f0ffe433b233bd0cf086650334019a80d4806ae069798a987ff22be8330a998d02c00e968200a3ff910f40876041522bfc2ae491570e991980074b265fd0d7c06f032c105801ffd0ffe46cf838181c54112945c3265dc15fe1d32121c995318ed0aaf105519390c73090e463b2367c1c0c0e2a0894a2e1916bc0b5f32a305d6454d082a8292a297c25ea8d67490d16c685c3216c494cc1af81c1c07123283090e463b21c151c1c8d77035f01c041b3e0e2a0894a2e190b6205b0089504968c9c856682eb22a68c11417110988099f05cfa313c27e4261c40b4316c5cfc10052972043a021e082a88ee146282e2a64e430d0863942b322b390be00bc60bad147e0b8b04004218021a840b410011a9e9487466b810c010d4523e0b8a8c764633018c40bac86290c93048647a703a581cb4246a1e56879e446f96c48292a12b8239e1212080285c544cd013303114175a31b6175a080098654ab60261ca5e4148816ec0a7742e0a61c463b41005316489be420f044e823025c5c45fc436c991c118508c084452ad105c44c77261952ad804c504d3212e85cfc2f18177e18e627283c7e132e40aa0c20190a106e866c466d21994199c0679067318dd859f8e5f82e2253307ff41470280c3338338c10012ad80816425c89a682e2a149113b485f121b30bde0a0d0b060f8b0b061d2d0d764360235dc0d820daf038818cb8965846182ac16078200a35f80db4082a44cd84d982e222e6c2bce3e1e0db20e0e31890a77437421ba91aee06be038298c5870798bf863b232e80cb82bde0c7498c31ffd06d9038918bf8667a5cbd0cd006102e9d05c5483205e500c7084d942f885d6831482fd831cc17150c640bdf05bd857c8304865482e2a31d91ffc86160270213790ca4564613ac26ea0b043e5a2e7c187a121c85c547ff218580b64049e0c502564426f4243918ec85b2024f0192509c08a461375054c105505fc25370ffe461da5c7c2e5e15dc486d944c862716ba82d60c9e835f01ba81c544b4a0b640b062253097e105504004292a61952ad80a160230a1345105e25ea20c813661b1e96ea46bb81c1483241001086c0561441b09a682e2a35d90d808d77036081c401c1e60da194e2d9a0b8a8d764360235dc0d8207100707851f831c41c48307285f80c71156c09a504864292a28ac20328c4e027f0147013ec84701235045115d5045102280c268200212191ffe0465023302338119e0916039e03a780ea08ea6075581014091217af074b22d3814360cc707ff260cc187686ae4334033bcc1ec5e5c292c14950e7484ae0bb216c682e2a38380e2405d6431c22ef8637c17110c748ffe460d81ce9304285e9065582e7d0d4886a64332819a00d3c0d5a06b505d5830f42ab841543ff92fa4061e4bf802c180b88863a47ff26014173e8bcb0307017a80c8486b4466701a800b340e9b45b782aac2fbc0b864380a35dc1bcc06f602b485788292a18e90d4886a5435321994199c0668033b01a801ad406424657016641d368b6f05c323819095c06be0bd416c682e223ff9181c074c42c205fa0173e97e10d4905c445e5817a82fbc0e9b42cd234fd0cca069e2f5304ae117f05c545b782aac170c87014703235dc0d7c0705037801759152e2b1e0b88863a463b23ff91ab486ae4332819a01a360d3f03520359c19de0b9f486385dd00c1c05ea05eb039fd140e064242cd03a19160c064a074da28fc16de0b864380a35dc1c4e1650431a064982e225e74173e86a44332819d8bcac5d5431d414950a140e8642e2a1b641c1c07120bca041900bac8c660c710ffe4bc5818790d5c8668067797958503a293828145e4039d417152df6906405e386398292a21bc095c120a0a4a850a13ff05c4431d23ff92ed417700b8f830ed1ab486ae4332819a01a8c0d6706b7833bc0c84873a4bba05ddd17ae5dd60cb29753043785608292a2938149e5b1a1ffe594a0c748ffe4307019092e8c886f0e750525431d23268192c1763439d2285c3a0c3ff92ebe0c3b4ba88d5b87ff23078183e073a42c721a790cca067004551171832123268192c163a1ffe05522ca30cce069f058e8607064286b50642820024b2c2bb8841808c3063a464b032682c843ff91ace8d6a4332819a01a560d5a035305c5461dc3ff90cc88ccf4332819a01ab415340c3d12cb0230a5cc827f4223a090c89360497859087ff219912e46333e0800848647ff855a1102c890f04978211816dc59c20cca066806ad035a8b8c43ff91a568d2e4332819a01ace06ae097a8c3b820b0816823c963e82e22158527461582173e860e0c850ce720d9170a1877098f140d045913af0b9f43070c3b82e2218e91ffc8610060f01909207a2e7e09882e7e25e01c060b8a96fe18ed044608c30c4606238c6f8b758642883204da835f07128487231d91b1e86ca46bb835fc0d9c0e2706eb058f424b41005118c9590244512c10b850c0e0c3d040142e2a363d0d928d77035f035d80e0a06d9026ca1369097c097b02eb2266c415435ec0db204d9426d22658b0b429e814f6157a090c91e00242a121111b6091a4475859cd1f3c0f9b25eb0c76451f818c4b20c23bc503459ac39d423acb1f423bc4834237c483416e818542bda0a3259360d921606444b08c78687026d8b1642d5864f414950c748ffe43440359c0c848611028f04e982432149523c00530451b828ec09ec091a446d09f6825f05d68703a5a751afe08ab036508c6836ca5a490d7c08ae036488c68380a381d1aee0d7f036502319118e88ae25b9040142248225896ec24391b5e86d946bb81af81aec06ce036496898a208c378afa049684872389d1c548e2b46bb81af80d820d8f06bd81b44118c95f4201b0486431d2144027b412190a4a8fff05b721288094c14c2090c8525425091f5859b016182c743ffc129c859a16d7040042432119408cc241a0d08269a170c8b8742dc949282002121908ca08ce09f3040042e2217b013fc0b9f435221a950cca0cce033b01a08131e842209090b5b0b1d05500b6d0c76471381c60b11c16c832a412190cf20d1b0aa7091a83742406c222210060d7c590218ec86ea07150586853bc1b880dca58ee1454246a0c928a4714ef09ee0a0b04864292a18e91ffc867203480356808c084614298230ed0c3c84a406579105831d21a201ace57e61ace190a0cca067208c105c5436c8383894fc32ec324c1b390da28d77036081c041c56586e199c33ba25c631da0a3019261ab4187a1c5412cc2253097b10550d8f08c5090e46bb235ed1aee06be0374044a5127c29de121c8c76449f0146425c8170608b0216a121c86c906cf92e882dd0cbb86670d1a8332868c831d219e919ee8cce066b81a241ad606424292a3ff90c224392192c47e208028b0704632231d1156088f10550525431d23ff90a609574139f064945af05c1831d219040e680752095b21ab92bb88668021a02a381a5c158608008d5a43572357d0cca0668066b819900cf20d2e067515a386b3a35a90cca066806958333cad2c211c230435690d5c86650334019901a5c5696097813f208f45706259611821ffc8fff042f82a9827b88d2b4697219940cd00679069f835181aae0ce7035704b2c08c08c3b42288309916dc0c5b166d06a446a7a199419ae0d2b066b0436c9ee4265c2eb4205921b612cb02b0210902304439c18ae449a1a568d2e4332819a01ace06ae22171139134d05c54563a17b85674239849fc178860bc1120463c46187ff43ff90b004e3e121c8d7646bda35dc0d7c0d8f06cf8231d0894125a121c897b026b236bd0db08d7706bd01b381b6e0dbb024b226e80898137a0800843629650611028b06428487235ed0d7c0d9f0715052bc24b4100110bc0867102d145228bf04004243219900cf21360102d05c447ff2517c134c9330461da13490bb80bd6173f0530451d064286ef21bc10de28d77035f035fc0e0a0e27070303898a41c149511d4051c13ff0bee157f05801ecf0679467b219940cd00d0603530517c4d3417112a0085e829eb04004243241b0125e0816423b0481820021990102c84c6023b149586b512f583b822fe8a97c1b041c1e4192080285c544b7025bc0ee084d845a7036bd0db286da46bb81af81afe0e270703044a51c4c52b20b88863a47ff22ebc0bb20c3a4308818480c8485680327103382e2217a04c7c19c90ce8866503350359c1a4c12f50a6104864a7d85258243214950cdc06720348011790a60849a111d0400440b2263d0ccc8cce0d05049a0497814c123ac1206184c0605186f040042e223ff9102c866443332333d0cca0cce0334035680d040d6a04c7a4bd417ac30ee0b888ffe43322333d19ac866503340335c1a0c0d5a06b50353c134c92f505cfa177030f410010d488d4f43328335c0ce40cd60230a111440b41991199e8cd64332819a019ae0d5a06b50353c25ea452e0b888ffe433924cc10cca06062305081644d3220bc230c17150d8094ab436082fd80bf00e0f0bad0432102d0665033c891a863b2494d25ee44a625c42e1a1aec8d7b4929a35dc0d7c0710071504b88894c10010a4a847604750205921bc866444ad148583322333d0cca0668033b033d88fb41a281a3609eb13ff049642dc12cc868304d2866b08168a3e04008285052249bd419d922ee51c628b8895a0352251710cca4a1e109c205a0b8a8b4e05c3a2e1925c485f805fb05d6833204afc40b4121928e21440433ca33d90cca066806830333ca35c19d90cf086650335019900d0a146809a5089f0447045e820021711130c10d805cfa4ac440b41211090a88eb25d705c447ff22fa8982c12190d4886a64332819a00cec0cf628810d4f173f11db4816937a866b8d4f82e2218e91ffc8bfe05ff8c3a85470561846f02a38976c17111ffc937a097a815850ac0861e45db937b82ee0b9f848d2478011d6121209e81d9a080084864292a171114f40a7b053f01ca81d1e0f47075da3d9d0f6c84ae043782af91a568d2e4332819a00cf20d3f06738246908c088eb0252859884f3878c827a078182002121922d484614a03a19940d3c06a109fd05038102c90de433322518094a0cce03500599847702a98113e059a4838a1a81199c19ea090c8679069f82469128c04a50b33067648bb937a89fd0205911dc0aa6022892ae820023ffc088a0418041702d6c2c8414950b888ffe47ff823b8154c0451024222db814b60b36461da17a462f44f703d541cd01cbe910f43392339d0cca06680352034b826f44dfe0800856142b024dfd151c0aa6205d04004243214950b888ffe425704edd0cca0672033b034ac1ab4116a4230a15850ac08424020c0205921bc8cd644a30229819ae048446a78296c26fe0546061da17a8871412190b888ffe4332019e40d480d67048d24bd427428ce7467524cc10cd00cd706970357c0ac28560461da2edc0bd42e7e0800848648b521185113e0946040b21060105c056148e284828292a4e2c7ff43ff921de10f4030e248d4861c1c700e7411814991137a83392339d19d4866503340335c252c0cef06af8121114b630ea0b041f020b88856142b0215180aa42e7e0b888ffe45f5817d05cfc1001090c85c449af83c581e368722073f82e7d0d4886a646a7a4cf90cca0668066b823780ce40cf6066b0205908c0889f1235040042432171126a08a7a053d81ca81d1e0abe4695a34b90cca0668033c8339c854c1001090c85c445cfa1a910d4c8d4f4332819a019ae0672033b033d819ac110f0861a119408cc120a090c86a443532353d0cca0668066b819d819ec0cd6048d2478023b608eb09050ffe4339233a90cca0cd706b38357c97f410050b8a896e04b784d68332867982c10f6b84530460835221a991a9e866503340335c0ce40cf6066b10c3858307b4886e0d6a8915867982e2a31d90c620c660324a17591c5486be1c1d0b0e16770b6f0b830b6f167705820ee50d9b0372814110a0a8c6708fd05f6173f06be25f1124c0add066506670359c1ab612f50c3d06be1c550b4e1d7d05ba0b850e2a0324a381894c416c88a4c151440b414950c748ffe465f10c886bb8daf86bb81bd82bcc13284ebc1585238a121611dc08de21bd0551102d0496422b08c6844b0571835f06f082dc064988ac8b86863b218e50c708650065b06498963882a8200a24391aec06ce04152223c24b424391b3e06d408a60496853ba1484324c31d9127e85c2428c914982d9064982432149512b604ac1235090e46bb235ed1aee06be06c7900f82d80649895b84008200217110c748688035202e7d218e0601090c84e982e2218e91ffc8bfe05ff8c3784bb09a684d3219a034242db859b42c187a7424391af69253435f02dd81b3e112945af8496870705d687ff2453c30f419940cec121609b4919402fe05d682d7128e82fd05d685c3216e424b416e85c34211840b412190a4a8679034401a90123490c7051d91f082d202a58924c2469147614c20c848611226f12010c75067623b9063a47ff249d524fc061e481c83258249a4976090c86ae46afa19a019ae0cef067501215125e1186090c926c481ca35691abe8665066b819e419d442a6090c8525431d249750cca067906b3824690c848a3b0837a19300ce8853043350d26831d23ff90ce40d5a0837811850c3c8c96220b0400487a081686bb235ed1aee06be0380838a8834c47c4321411851a6e8cce19cd12430845044a50d7c06f906fb923d83672367d1aee06be037d01be4161e2c9e1ffc86120453815f808c08aeb481a067288ca8d5f84632485837b442482e143ff90ac2914e0c3d068803520431c274c19946ad419940cf2478223c012160800841a020c0121522c81186115620aa080085c4455381098173e848443522199433b4211c4e7c19941a1c26da1aee363e18ec86ce4368a35dc0d82071607158401c0c9285b00ca9090e4463a363d0d908d7706bd01b381bd4049642d88ae783270b1a88fe890e833281aa8607c1b381b4e049645bb022b8255413e83b4c1994332447802424251c2984236c102c8474123506651acf094609d308164475811b048d4190919ae35ae09088485446d8478848d4237c723c3ff90c240afb18770474046f081682432149512b40957123508db090b04004218821ac40b41844321414c119de86680d2505c5487b2309c8b6417150bc246d60800842e043308168292a3ff9095c05800437812110ac2867843350d2f88b586ae82e2a31d923608a6b04f301370236805d648cf019250b6006080573a2f1832a417150c280af742f909de82e2a29dd23548614057ba17c8277410050b8a8c7642eb246780c929185428c02a6c09b8082a442b09d78200a30a815ee8cbb442b82ce82acc149509e43ffa12fe146a19ae33aa0b8a84da45ef04d682002333c0d0810d8102d05ac0939118a1ffd08db123505800437845a922c615860b00460618ec85b006530ae783520b9f8854042e42186867246752199419ae06a406b38357c871c199435241001199e0cef040b223b8483c1495095c086f08b524590242c17c065dc19a0677c14951ffc84ae0437816002304118122c433be1a5c866819cf06651a3705c542f802f7c2bc431d91ffc861621f1068409a50b8742d81149863b235d91af68d77035f01c041c54112c225305604357219a069742dd825542e7d0c0c187a0b741926121c8c7646cf81ba81c0c0e2a0894a1259170c84a905bb829dd194e19260ac084d2434c2335c343426d8274c10050b8a8a7f02a083dad0b620b8748830571820e082a835f0e0685c3216c016ee19261c0c0e2a08038b8782e2a38380e2405d64637a2f6c31cc24390d920d9f08068462835f06d98200212190a4a8816448d21090095811820a4a8a3702850501821c821dc41541001090c887e043f88be8292a18e91ffc90390864061e886b8dea8243218e90c848d6746b5a199419ae06aa067b8303d088c246a1c4e8d770e030c9f0c1904bc09f305ba06138af782e2218e91ffc8664487510b982e2218e91ffc867948542199417fc0bff203505c542ef0178031cc14784e7c40e486ac1711173e8aaa481a86a5820024018243419a0667c100110be40c220c818e20984134a1af41c0a1aec20aa0b88863a4867a2ffc218e903d0c85052542e2218e91ffc861c461da2ff8197e190a0b88863a47ff22ffc84b41001090c852548560205908a0085f0230241bc12b6246a0a4a85c4431d23ff90cc88ccf466b219940cd00cd706ad035a81a9e426e090c84340836041bc48d414950b88863a47ff219e519ec8cf74332819a019ae0d5a0353035ac20720642465f840f418768c1f173f048647ff81eb048d42dd824b416883ae441904d742dbc5c342e19170e8b7602d8849684872257c0962125a0d9c8d9f46bb81af80e200e0e083206398243224690a4a85c4431d23ff91eb60c7b05cfa307c0c388c3b452f81185088a303e090c904e0c7505254256011482304149512b6044408c31007170d052542302293c80b431582eb4171517ee05f90bad04004243214950b88863a47ff24134102c8450042f811810958095b052f81879187685fe060f82e7d0c80246a080084864292a17111ffc887e043f81cd01cdc08bf45cfa297c183e30ee090c863a448b86428292a3ff9197e06050c3d052547ff232f80c2230ee199c34aa0cca1a7220563ffa0b5c0582170f0434102d0b9f440b2353d19ae335a0c0c15b20bf41366160e40960d7c0e2a080381b241b3e0e060463a2319121c8b8645c3a12a0093c125a1aee35da1ab418720a4a8a2b028405308292a3ff909e0273a0a4a851e07ff218442754367c118c88ae092d09b6139d0525451b8293809ec13e6200a31da2004205a0cc20cc60c9304864667a19a019ec246a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17658 21753 == neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17658 21753 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scStep1C 1 (by decide)), (sz.scStep1C 2 (by decide))⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scStep1C 3 (by decide)), (sz.scIncC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scIncC 4 2 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 2 (by decide)), (sz.scPropC 6 0 (by decide))⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 7 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scIncC 7 3 (by decide)), (sz.scIncC 8 2 (by decide))⟩⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 8 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 9 3 (by decide))⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scPropC 11 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 4 (by decide)), (sz.scIncC 13 3 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 14 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scCapC 17 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124)) (b8 : f 8 = true) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 85, 90, 120, 152, 169, 180, 193, 207, 249] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b60 b76 b84 b90 b96 b103 b124
