import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 1187857) (leaf 44531361898509))) (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 83418980840616371656237074) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1237015) (.fork (leaf 30238650327047) (leaf 47830836371463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 101715094462601) (leaf 101715094446217)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 106113677910169) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 33538124849165))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770743823)))))) (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 64325524299813) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 1499191) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (leaf 127008023044231) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 113813212455051)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 130305886871749))) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 130306155323589)))))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 130305886822541)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 61028331806791))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 122609439695047) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341))))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 119311307530389) (leaf 121510330785941))) (.fork (leaf 117112149942421) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122610110881943) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426865737)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007394360208863641758)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004481728715))) (.fork (leaf 1941613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630434348) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 141303419347177))) (.fork (leaf 132507057856721) (.fork (leaf 149916247450678124604948656) (leaf 1990771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 135805189939383)))) (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393817) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607285))) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 70927023824991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4276487) (leaf 4227341)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4243733) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4325721)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4276581) (.fork (leaf 4227433) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4538761)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4407703) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4555241) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))))) (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 136351119769646))) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))))) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39730249820)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599))))) (.fork (.fork (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681)))) (.fork (.fork (leaf 48995361355) (.fork (leaf 49800766029) (leaf 50606170703))) (.fork (leaf 6185553) (.fork (leaf 113) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff03ffca45456745c5803f1c0fc80fca47e581f981c6e071c073d039ec1d66075a079f81e801ecc0f6707d981f6ab28c3ff8acd65664427e0397c1d360f2e03d0358707a543ff81cec0eaf03cf01ec00fb4d61c0fbd0ffe07ff948a8ac9e0fc703f203f291f9607e6071b81c701cf40e7b075981d681e7e0f6607b383ecc1f1cabf41f9d56222b20959251ffe0ea66b21d60e87ff03ffca6bc550943e4a2c3eb07548a8161e1d8aa454042a2b09958a1ac36d63710b383ff8aa968ac7ac6d522a430756152915158b87caa84fc03d428c551794f8daa4540710079701ed00f74b56443470fff07c781cd81d4c079a07abbe3a87ff03a1c1d7e07a603dc03f697cab4d7aac1c842a2b099553d1cec0eaf03cf01ec1f2ac17a81cfc0eb703d103da9f1d43ff8ac148eb729af07e887ff148a8ac0284960705839381d360e9f0757d51d85af23ff8a6bc550943f6038fc0e40074103a101d780f480f4a07b703dbc1f7607de07e795498aaac8abb1b9c922100f8287d06aea226c813660ef6476f227d8a6ca8bc602ef02ded0dd28dd646a30352c1b960df3035b01bf818948bee1179d55882d723ff838ee1d0729eb1571109e209f604f9827bc1dbc878c4793a61044dbcd45c80f555a7049582d79ab5ed5b22add82ded0ba055ae0c4d06e946eb21bb11a8c0d4b035401ac40d6c0d4f78d50ffe2aae1560476f431291be686fc46a301aa00d440d6a035a3c6a87ff1563018948df3437d237d91a8c06a406a581a881ad40dbb06fd035c80dc00dce117994fb41f5c8566053503ff82572228d476f214b03082151216bc8ffe2ab203b79ab02558342e8030bca7583eba16bcd57516f705ae47ff016f816d6d579430c83c9d09e48eee16bc8ffe07d722e3a9d642d790dd28dd646eba35181a960d4e06df81bb81be606fe06df01899179c85c82aaa22fade8fc2d79aab81dd646a3037cc0c4c85d02aad8b7b85e3536e837621aa01a9e4ae60c688644a775247e29b6d55382b3228d84fb82d790c4c912f18950ffe2aa481d041d7607a407b73e558563954b4aa6055332a9d954fcaa7884fc072f83cb9f2ac229c0e600e677cab247eaa710a4e073301e59f2ad48a8a0645237074581ea1f2ac381c1c3c07127cab072603a701d41f2ad48a8092c0e0b072703a6c1d3e52380ec50ffe291515469092c0e0b072703a6c1d3e0eb3475da1d89158f48e2aa12d50d69af03f1c1f960e37038e039e81cf6075a079f81e801ecd53ee1ffc07ec07b703f3ea82c3ff8a4540fdb69af0fce87ff153e41f948e37038e039e81cf6075a079f81e801ece0fb357e9047245af23ff8a6bc0e3f039001d040e84075e03d203d281ede0fbb2a0ca1508a8b68bab062302e3c0c4854cd44d9026cc1dec8ede42ef02ded0dd28dd646a30352c1b3e0dcb035b01bf845e60b2f030502d5d0c688c8b05a501499141c11fa16bc8ffe2a5383b790bbc0b7b4374a37591baea47e46a30352c1a9c0abb2442036fc1b9606b6037f036f80fa0a2f30e3b811c91ffc0b2f030514f5016ae863447d72159816940a6a023f215110a58045915bf0b5e44bb151ac16f68b9a02e8824ac1ffc548843472741c193c07d04335122108420143f46e5a35181bf40ffe030503068a4f0863443c6214480a2009e703c22fae8793c3ff80c145445433534f58193c07d04339034ac910842100a1fa372d1a8c0db706fd149e10c68850a0645818f80a240510055d22fdc0f088f274221012b04d3c16b91ffc06e9523f23518910806ee03e822f393a0e53d605cd02dada8b80c1a0f1909e7486105ae47ff1504ca836c88403e8350f113661d070c2094f58a89084f104f9827bc097c897b43c625eec793d5115165e060aa86d05ae45af23ff8182e0c1a05bda1e31173409e748630ffe076f227d8165e060a2a1721ba51bac8d4606a58372c1be606fe1e8b8b5785af2305c0c140b7b6a11018d118560c4b46f9a35180d440d6aa83906fe46ffa352c0d500d4a06b784ae5eb5491f813ef4dae1ffc07c15b9c891f8a81e54124292540b8a152352c1b5f503a70c82d7a16bc8c1729298b7b87ff14db81dbc89b329ff81f056e720b1729b6891f80c4c892ba6d70ffe058794ebc1f5cd3e50313237cd0df48df669b6a35180d480d4b06b5037e81ae40dce1179811c9165e0b5745a30168808fc863442844d5e87ff14ee445e6537a03e8215783a0e53d20625a37cd1bec8d4606a5837e81b9d4f520cd495a981a70b2f030553608238a11c91ffc0616030c83c9d09e424074329032ec0cc414f90ad1011491dec8446044581e1108ec88fe023f21444168c13c505978b5786b521ad91ade8d4606a581aa01be60dd606ff94da4625c2b9ca758892ba7310ffe0313237cd0df4d36d46a301a901576488406dd81b800fa085660535071dc3a0e1841059782b790a581512080085ae47ff03ffca6f407d060388157814d41c770e83861041834054443c62279c480e8652065d8198829f212d3445321939104e0c9e0335033d8097c8b8b0a5d488405af34db4287ea47e0625a372d1a8c0dfa29b78637c5bdc17285af42c3e9b2c37cd46d637da182e060a28a30b5e46178185854e62dee16bc892b0e40071b8393050e60c6885a216af0fff2915149f912ec52c74563815840f8c0f8f03e403e581c540e2b039b039b81d4e0f3607ab81eb01f2e89f605e502c3c16bcd30442db09b8431d45321299d235181be60626431d018d112567262080284724351035a80d9c06e406ed037e845e606345378237d91a9606d106e70aa5d0c780b57448f016a5185e26250208a994512d490be08028472462f030ac18968df3437d237d91a8c06a406a581a881ad406c106ed01b100de406d1117989894552e84114513014480bf0894a023f22628087c266e16bcd2de297714bec16f686e946a3037cc28ec7562a5ea0c170313237cd1a8c0dfa388b0b5e462f075613abc0b9606a30775826142d790be80be605bda1ba51bac8d4606a58367c1be606b6037f0312d45e606344645257085af23ffc09b009b2028c03bf90eecd2c946a30367c17cc0b7b46eb2352c0d6c06fe1179817d00c6885121177052685af21ba4e6dc11c91ffe522a02c414aeca564847c047d038ad1c7c0e4729490e4a823923ffca45408f6047b839b90e800e8a2949074687ff948a8266a52a9479781eb10f640f7329490f76a91514a29a54687a944fb02f29303d48a8a52c863207ef227d8179413cc46f9a37d91a8c0d4b06b5037399b8d48a8a5228eb2076322f291dcd48a8a5188bca080ba3f1923f48ea528813cda1ffe0f8b03e303e3c0f940f96071501cd81d4e079a079b03d5cbcf44cd4a4ec872603a701d401d65100682b0860a18955271431903a1c0f4c07b888030fff293581f180e6c079a07abc401a91502b1c0b10526144538381c1cbe0e66073b148e0745d48a8a4ae8a4e038801c481cce0f2e03d801ed0a4581eeaa454524303d403f1a200c2978a4a08a73151d0b2f052f02d6d1b9686e646e7235180d480d4b0351036d81b5e513b0a95523f4238a23ac0e331006a46c84fc070f01cc00f2c079e03d0d22c923f05dc918f510050f644f3646e5a373d1a8c0d4e0374837a82ee42ffa48fc1772485d0471462723ff81ffe0c3b28ec21638163e0591062d81c600e34073a073b83ab80eb00f3e07af81ec41f668fb607db83eed1f7c0fbf0473823a80c520f8b5f2a8326c158e0588123f090b94900503305d583ded1dae89b304f502cbca3dad1f10a1522d6d82720d4b06e5a35281acc0d4606ad836dc1bf441567fc322f363e7a35a9168f184e16bc8ffe07cd2157817d405f203bc22ded2a8cc26305cd019480f028d070697105090bf822f342ab3301814d43e9e080085ae47ff03ffca2d6880a024b024b8125e070407058392c1c9c0e9a074d83a7c1d4c8eaf0759a3ad81d6e0ebb475f03afc100c05b2064d82b1c0b10247e196c146cd463c9017081a83a3910bc1d4617fc8bab080b840d41d1c875144d9827a812ee866a466ba19b1193c06520653819800ce40d37065d833cc1a6c14f90987146350b000eab44958e4e1a06c8d4b06e5a35281acc0d4606fd1463982d0ff8617d485d60c42d18903aa2157a8c1d45608272074a45f501d216d78d8b61ffe097742ed019a919ac8cd7433623369193c065003290329c19540660069b833dc1a6c0cfe0a7c84c380c4497cf42a32302c297416b9189c8ffe07ff945450b6805ea062d01c780e7c0e7f03ae03d181ed607dc07e7a1fa41f8ed13e1f1f22f363e7a35a918bc0b4706a30d6ad9fec16b9189c8ffe07ff944b916d40bff062b839181d0c074403b003d381ee407e003f501fb11f9687ca5f2a8326c158f44be08028b2f052f02d6d151c8dcb44250351808228db2041702a682aa416225f7c11c5189c8ffe07ff9429509f809fa027f0386c1c3c0e5e039801d381e56079603cd21e781e7e87a203d221e9811cc0474064d82b1ca15c247a45d59431ca21a0798481aa2c3923f415080b10247e281983b2d136609ea2873a1480124e22f346b5a35b91ade86a406a701aa00d5c0d8b0380836181bfe0be7031a25c481e6e855e0be9a19482dc6868005f502ce847080ee642621098c2b763bee080085ae45af343281e6e855e0be9a19480ce205ee05f5017c8204a8ee645bda10f009928b9a024f02dad0d1c8691464f032a80cd4067c032a025ed64ea2a2e1554413905f5369282bf091f8a066103503cc216001e74892b05978e4e1a06c8d4b06e5a1b991a940d6606e3835180d480d6a06fd035c8a15e8a3f7ec741a473b3042a1f1b3429c0f308bcb081aa8c5523f4217890763b2e080085ae47ff03ffca0528a4e0527814a00e20071203990399c0ea00f2e07aba1ec01ecc8f6a07b721ee0100e040402d882d9c19360ac702c4091f865b05032281983b39136609ea0495850a91a960d4a06b3036bc6fc407aa42ed141c80f5cd036682da372d147e0d462054247a8627216001514d0481b5da19f119f4867e467f21844193c06500653832a81a6e0cce069b03368261c062e425f218890c0c251ea06c8dcb46a3035a87fca8bfe60b403d690abc0544433e233ed193c06520330032ec29f215a205f507748545219f119f68cfe5b5da32780ca40caa03300333c0ce40d37065d833cc19b414f909870dad4921c2d6916b68b469c5d10174773092b0a152352c1a940daf1bf101ea910bc500d1d9d0ffe07ff93ec9114e0e0703930397c1ccc0736473b039e91cfc074147438326c158e500c42c4091f81256142a46a5835281b5e37e20735221780e5084fa9f7b4fbe44bb026cc13d44fda02c4091f89f800e6a42ed024ac28548d4b06a5035981b8e4ff305f502f9c44c4a6e1039529ae96c3009f20e594fe205978e76516b6c16806e5a1b991cde8d460352015781ad40dfa06b9106901ce48a6a9f6b09ee04f90396d0e58b20104bda12b08284395e0afc247e27e0039a90b000e724597824ac8f228b5b46a58372d0dcc8d4a06b30371c1a8c06a406b5037e81ae44fc2451f8fd8d0594f079834882ca206a3a374d2f483b0e51247e080b88c1417d40be7113122e684dc299ee1516b3ab5238867ca74f13ea90afc4be544f5016201ffc0fff9f450ffe07ff93c8909e209ea027a027989f2e07e407e521f981c6e071c073d81d680f400f6703ed0c7e07c743ff81ffe4f3327c401f180f9007c947cb038a81c560ea7079b01eb019364f212f3d0401423923ff89ef4881b0207011f011f40e3e03902391c1c1e8ac7064dcc5c8200a3ff89e424f6f4208038281d3c0eb2075d01d790ec31e561ffc4f5907ed03d281ede07de03f403b790f188f274495915b59db28dfa437f237fd1a8c0d4b035401ac41a940d6f9ea70b5e464d916799ea48b7706334384895cbc03a7a6a1c380e220719071dcbcf9305a2f2c266a4f3d479781ec81eac8f0e43c7224ac87d8942a67770352c1ebc8d6665c710174374a35181b3e0dcb279b0980e3cac11c90b240b260b550401423923ff81ffe081e040f811501154047a047b023dc1cdc874003a123a289e420c9b98e54e9b97cb0ffe07ff82aec9e348e6e473da2b1c3a143ff81ffe4f0503e303e390f9007c947cb038a81d4e0f3603d60dce40ac20c9b07bba1f119d444eee22cf3306c7c543ff891084f0043ad22b1c3af43ff89d5c8ac71b9c83f681c7e0f4a07b781f780fd007d043e0b3a881dbc892b027d13bb89dd63eba0b001e36451b4ba587ff1304436143c39276bb3a6d09e809e603c623c9d116e0466023721ac51a8c06a2095c8f009192e064a0c6905ae45af23ff8974a8a36051b828a8145e04f404f30741c38ee078c4793a4c74116e046602a322a2d450c046e429b02dad0d6286b242df0aa41170c0d46035202ded54e42ac506cb035c8096c0c37077b21e1148de8a0a294f0ffe03f203f290fcc0e3703d003d9c0fb407ce456303df963f089b304f5017689d36fb1e08543e3a071bc73b823923ff81ffe4bfe268d03f680e40074203af03d281ede07de03f403f290f92ce4445250292c192e064a031a237e90dfc8dfe46ffa35181a960d4e035401ac40d7006d6036d0372c0de20d4a06eb036cc1ade4e5907d73397515760562244201f050fa09b0a076f226cc0bb42c514e838b1e43f6a8ef6449f8c7340f18847e445b8119023743ff89c1e0ede44d9ce558200a3ff80b00485d0f830b2f023923ff816ac85a105a301f411534047e47ff1391c0f82ac7918e68ef6852f0155108812d269b62247e049583ff82854bf5406a5835281acc0daf036f01b841b8e0ddf270783b7913664e0945d5938410a8408cf9c57059a059b1008023942d791ffc0ace05978297816b6ce1103c633860160c8ae702b304cf93d488b8f02f3320e50ba208d7151f0d16468ba3278194e064e0347019b1223427c8a69d1c4c5af43ff896ba07c142c003eb909f468b213660b2f05ada372d0dcc8d460352035a81ae606c106fd035c808e48ffe127d216000bb40fae66ef228fc0a4409ee04f903c9d0f18be8e077b2c73408fc846405a30247d9bce41f90fa104014224011280822898a045b021fc11b6841813370401423923ff878d4cdbd077b255192a7a22a20329053e40fa08cbb0673833cc1a5c31c302d081e119b7e047e422c811b908cc08470793a10457d1c082e03c62282c485c119066dac7260802847258e6811f908c80b46092322128108c0afa448fa322a203c11c50b5c8ffe07ff82aec0ac4488403e0a1f410b000fae449582cbc9ab84d7f076f226cc0bb42c51563c8741c1dec9fb54c45b2b88127e0b8705c5012800ca4078c432d032ec0cc40cf3068d034e81a7c08b704f9053e4261c046e44532937408cc087b4793a120018e6cb8a08e484fa0d850f0e426d60b5742d102d180c68847e4284011649ae28d469ad506b1035c036fc08dc890b42bc0154056fc11c90d441a2c4359235990d480d4b06b90373816ae8b46023f211640aa4242e17564d25427d1304436144ae61e1c811c99a8286a246a301ac40d700dbf06e5929f808dc8b574232015e00b44047e42b822b7d0c688c7702a8090b823922d79345892b90359235991acebc0203520352c1a9c0d72035e037380d800b5742d102d180c68847e4284011641216916a043f02ded12ac05d212fd0ffe076f226cc58f22c51477b216f80bd286ee46ef32b7c6efc3ffc995407e403f301c701cf6075a03d003d9c0fb40f8e6682a2aec0ac00ac603e723df962a60eda44d98176962d5340162a60eda44d982fed79ed33f45ef0b1f45a850bab267c83df9909e40d60a84058007d52c54c1db489b318fba37e91bf686fe46ff237fd1a8c06a406a5835380d5006b803570362c0db80dc606a5037581b0c0d6f137202fa808e48b5e4779a13102a8c953d11510194829f207ce4697034e80d42130e02f905805173405d202e8817406eac4cae265f8491c156cc6d6423f22a7809ac8a3e12170471423923ff8167405a6023f223f808ecb5b9078322fe809ac850a050f0d429190e86120f25047242a7016704dee5ef2193613350200a11c91ffe4c7e42c902c98164e0594071b03ac80f6407e103e322b1c0b548dcb4373235180d480db70374835681b6c06e0263f81db113664c8703df22fa814bc1ea46365855485af216000fa885f205bda5ef01f36ac79279d101791610401423923ffc98e0881e040f81150115408f6073723a28158e4401630423b98200a3ffc98ce8410038303a781d4e87610563c8ea8200a11c91ffe4c5b4207011f01c568e4705639100112ec43b847530fff2625a3cbc1e6c8f4f0563910059898079942c003ced125604fa26088405d30542f2d2e6c100516bc8fff2613a14a40a540a56052b81eb11ee60409020602dbc0b740ac7123f130bc1eaccc300767a26cc1256142a66188352c1b5e90828564fd2620828ee60b000f5e63c8a24ac165e0d4b201a81b8456fc3ffc98160f960bcf22aec0ac8056107bba1f110b000f8a6200a24ac09f44c11080b8752d1ffe04d804d903bf939da1dda0dd286ec46a301aa00d620d4f34590ac72200a25d88f2a84fa87090d6a46b7a35180d500dcb06ff816a90b44415a1ffc0fff0435838181c14070e0388838a90e320e37471d838fd0e440c9b0563891f88802901705f508c1417ce226245cd09b8409f499ee1ffc0fff25d2a21ac1c0c0e0a038701c441c548719071ba38ec1c7e87221f2a8326c158e4bbc0713b2f341c1c8588123f0405d18f416b912ec09b302ed12ed0258e865c465dad4bd193c06520347034dc19ae069a0987119984bdc2c3894c00e0e44d982fa80e10cbb30963a124219e416b90cb88cbb464f019480d1c0d37066b81a682a3493300987025ed173e18861ffc0fff239d9255c972007e407e521f980e380e7b03ad01e801ece07da07c721f399724c79f153f2f3d87bf2c7e6568c3ff81ffe4b4446470292814960c9b03250325c1fb4072003a101d781e940f6f03ef01fa00f9287d0431a237e90dfc8dfe46ffa35181a960d4e035401ac40dac06da06e581bc41a940dd606d9835bc15344b5f03e0b2c9d0abc09b3076f2162039308bab19d5919ec7d74dce40b112d72906b1e3e0802847245af23ff8165e0a5e05ab21551969285f60220021fc16f6847e4208a14f0168c0a8e64300fae8200a2fbd22d43adc54ab25aa87ff03ffc94ba0fda039001d080ebc0f4a07b781f780fd007c943e832be01dbc89b3049592c9d6e720b0e2592919e01dec953d0a7c92c1115348b2f0af20db287ff12b443e0cdce448fc142a46a5835281b5e0401423922d79165e0a5e05ada372d0bec0bee06a302ded1ad40d7306d9037e81534063449c7a110010fe047e4208a2d28144c053c0547a211d920455196d700652065d819b8130e0b2f052f015510bdc087624d1b63b84bb016201ffc4a6003e0a157895a284d804d9028e80f088ef64495813e895aa8bab19d583eb995c44a774d16248c253f41ac50d648d6646a301a901a960d6a06b90373808e48b2f18e6885605abc720090481c982534cad08e8449b6862723ff8099c4a8442eb01760263a868e468f2347d0d209d07464f019400ca40ca7051d028ac0a300666033b0343c0cd00cef0345034e819d60d0e255383c9d136c0a1e21b5b2aad0c0c062e431f4407820024c95137e8414128d0ffe254a01e319538c358030403eb915964a77422b0910c56bc3ff815940b2f05aba2ce895008a6a030a0aea820023139137404a405050136826a205264289018d118d4062e4309013a913ac883f09630ffe246e228e867560fae653ba11c9165e1a2c422c82d5d1a948b463e8504724237211c108c812b94351235291a8c0d4b035c01ad808fc8a0e059b10578358a359d1a8c0d4e035101b00257204c2647084c19b9c891f8906b20fa1ffe49f603e301f201f2c0e2b073703a9c1e6c07ac03e23285117564a1642a1015780bac05d8098ea52bd0d1c8d1e468fa741d193c06500329013601364051c051d014600cb80664067b019f00d180d06034b019880d000efe43bb28e100b1004004238a31391ffc0fff0495813e890481ced07c530d6014d40a874297220a8104e089f4445811d909048b2a0595a2d5d189e0b3a02fe055687ff85fd07bbc3ffc942218341eef0fff02a1126d90abc04d804d9026cc14740efe43bb21da567560f8a42c2024ac09f41ced480ba1ba51bac86ec46a30352c0d5006b1035b0353e33dc2b1c932649c244bb04cd416bcc9e345bb816f00c640c66072383a2816e649e542a102f2e4c343e193c5d26da0802847264eba2078103e04540455823d811ee490824d6324264db5274993a607be64b949b685e5c97da4e722f2c48f48e1f930549cb64db226ca4e2c1c500f32075207ab0d3d167391e564c0413902152b3f1a4d9a1508936a49b644d981dc01d9e0e0f03b301db00e5233b18f2b46078e5b076e44d9c88ea4d104cd49358440143df224ac0b18e50a08028472440f0207c08a808ab047b023dc921039ae1116227a16bc86020603818c818cc0e47074503e19165e0b0e099f2297845e68ade633d0d6a85af22eac93068b7702de018c818cc0e47074502dcc0fa4c98507c3278b92bf44c753c5c741e916125c61d3c0f2f1305a1490161d229208e485920593038d80e780eb203d90982d0a4805ac458748a384d913d0a4b404e2092d4496b42ed01e6523d41d9923d41f010bb41dba0a84133524b2325743b6525891e5e939a48f48e1f039883a78161c970a13661330468fa19480cc414f94b1d0401423923ff81ffe0aaa249b2206c081c0872021d011f011f40e2b438e238f80e408e4724420326c92740e0f44d9924fd0bb522a68ce8493b42a111fe89c85224c38a524dd17740bcb684b0be73d690ffe07ff924740f8c0f8e43e401f251f2c0e6e075383cd80f580561064d85e79161c0fff07bbb2485295e84fa8b1d0fff2449a26cc86e81da60802847247ff122109206881e040f81150115608f6047b839ed0e80074247450326c92100e6b60961224d136508d2161c1ea45217236fd2bfa40d608028b5e47ff123cd0a540a56079781ec81ece87b607b7a3dcc193605881f63241d9179c3ff891ce8e9e075901d691d74075e43b08326e47451e5512ed100667ff10061ffc488c646d83f681e9407de911f040145af2252c12941be616f747e98f190472464d922f10b240b2602ca0319c1f7407e10479923090a8448c405f503bc99192076c45e5a68ca3fd2dae08ce8878245d5a5f084d98ced43b641ef9917a489344d990dc43b6442fc9c4522791e8e0f4f02c4122b80f32a6022459a25da2cfc1d99915e8bab027d260ba303c65182a109808914a3ec06453a2eac8ef84cc28ce847fa4c030bcb4ba3137646e5a37391a8c0d4b0374c78f85af3223d0c620b732449078b89128854212bf22f2e200c3e198c0f1aae1756058823e20bfe82c4488183e03181e3cec3ff80fc80fca43f301e800fb4300445fdc85087ff02afc0ac03f2a1ffc47b2099a9215114940a4b242ba326c0c940c9707d7218d11bf486fe46ffa35181a9606a8035881b581b7e0d4a036f037581ade056624301208c0f82c85b47ff0176839303b7a1756485b4200ac55d906cf1aa1ffc47e944d990dd876f43ff81f948bfb90910ffe242283f299090c84c46eb2352c0dfcc8fe202e1035076d226ce356cbde1136409b38f510ffe123f11f9c1f5cc83444d9920ec76f51e3d1a9606b646d1092b027d456d8200a4ef573b288b62bbd3a4916bd481d049583ff82854943f46a5835281b5e06de037081598904607c163f4a17681dbc84fa26d704015d6e27a9114bc082f16c98a8e85af23ff81756451f23f4a15081256143f46e5a35181bf448101d248ede87ff11fe81decc80103c222fb80c68863e22a0012f912f6b24f4c0aa53e52306347e17dc0b5e431a2144882b085d002fb0b7b8200211c51ffc0fff0aa3254f40ca414f9065d83428157c04524453210f010f4080b4443047687ff1181c3e0ccde512ec09b323eb890b949000bab23eca8bcd8f9e8d6a462f0cfc91a8cd6ae82720bea8f910b47121722eac206a467423e791f2d8b891afa45e68d6f4354037fc82b504e40efcb6b87d9b4676630383bad6d701dfa08e48de646f531ee51a8c0d4e02d2035a81b9e047e5179939786f3237a91a8c0d4e06b50373c45e62d6a15ce47a744d9026cc266a0ffe23d403f291dbc85a18f25479540f50ffe23cf216840fc80fca57bc22eac8e78c747206b13358f39472d0f81478a44bb11e518f2a2f7845d582f2e39e4326d9bcc3ff81f94c6c68d9506b61179b93886a5036bc218eeb721ffc472d0f830ffe23a783f291dbcc77523bc229c88f00864a064ba3a0a3bf08e70a1548bcd473c35aa1a3e86520331053e52b243ff80f8285da8e5b116a236302d7948fc0b7b453d017408ed8914845e704014239250fd28548dcb43732352c1a8c06a406a50371c1ab60d6a06db837e80e000d72057d22ae9122e084b0597811f908229169022e021f80c688c7a12170b5e42f911cf917564743076d2a1fc16f68dd646a581bf84f28c8fe19363379523f040d417d4daba5ef08c9b485d472d1efd0ffe07ff810a87c7407e407e521f980e380e7b03ad01e801ece07da181a0f8e85af23ff81ffe4663235f03f680e40074203af03d281ede07de03f403f290f928fae43e822afc0b4205842363091f88d940ede6387b1c440bd085b60bd306ee5187c21485af23ff8165e05aa46e5a1b991a8c06a40351035a81bb40dfa037011bb016f68b9a053d11be41decc407431f01869374c3ff86d7035075a82a5ee00f088c1f142582ea9097c896f0bd829b98793c100508e48ffe0298817d81decb6b80aa3254f46c3006520a7c81e31196e060e0573222e81176047e4208a12181076dae60802847245af2226822d40b7b42e8029e815f48aba448bb2e0820d36168495813e8287ec68128550a4b03250325c0c688dfa46a30372c165e2d5a1ffe447807ff91aac0fc807e6038e039ec0eb407a007b381f681f1c87ce57bc215808cb00eda543fb202823922d791ffe469542c902c980b280eb203d903ee80fc207c643ea23e6d158e058402d52372d1a8c0db7037485ef085a42d791ffe467945bb816f00c620c66072383a281f2c87d843e922b1c0b42440142c2024ac09f40b5a5c9c2372d1a960d4606a5035981ad412b97fcb0d461b7f46468b3f06da4985b25683c02dae0777c16b90c9c8651432a232780ca40caa033501a601a74069104bda4c380c42862245cf891dc5b5c16b90abc1d070e3b88a180a8c8b6b5548217100c9cb2470ca30fff03f201c701cf6075a03d003d9e1c4c11c91ffe4646459303ac80f640fba047981f191f368ac7240f0401423923ffc8c6c881e040f823d81cdc8740039c239cd158e058802d082cbc874a91ea08028b5e630922b1c266a46284295029581c4c040907af23d6d0b420b2f6793047242c4118811d3c08f2079da1e710b42481e08028b5e523d2cfc50bc20bba040d838bd1c5c8b7b42d082cbc0dd2921c0b550fff03e4038ac1d4e0f3603d603e290f88858402b0979e827d43ce8200a11c91ffc0fff05739147c57c41e3622f5a2078103e04540455023d811ee0e6e473da1d000e848e8a039c215801936092b2181a162009f443cd69e90ffe07ff917791e5e07ac43d903d9d0f6c0f6f47b983d6d0ac00c9b87c5040047ff03ffc8b8807e407e521f980e38075a03d001f681f1c87ce42b00c54c1db4c52d143f913105292c54005370309812f684be5b5da43a823923ff81ffe45b5447d83a781e6c8f4707a523d3c158e0c9b049590c0d09f4cef68af88c9b22ce116798a5a44c422a0025ed097cbeab22d09169d0c62063288030fff22d101f180f900ea731bb13ce8b3f0fff22000e2b899ac40183b701db2200c11c91ffe4593447d038ad1c7c0e47071722b1da9d413e81ffe458e47cb22b1e1c243ffc8b1045834753a3ae8158ecfc61ffe0fba03e322b1c8756982e1ffe457e03e401f110ac25efa158e133567e30ffe07ff83f680e40075e03ef01fa00f9287d062b302afc1dbc892b027d1159c0b10142a46a5835281acc12b973b3064a88af04004627314b48988451522a0025ed097cbeab22a0a1a391a3c8d1f464f019400ca4065c0333033c80d300668069d04c380c5cbb720310ad4d00c448c260303031bc128e851e42010209812cc84d0113d092b8a7d066a5238c4d982d723ff812f684be4c0a8faac30d40784477b21e3113e40a0a2295228781e4ea47812468b6b8a7ca858d184ca4960a4c8d9f4368235180d4806a206b5035cc0d8c0d720364c4dc8327219450ca88c9e0329032a80d300d3a034884c39d94c32380a420a4705250292c0c940c97031a237e91bf686fe46ffa35180d480d4b035401ac40d7006c806df81ae81b2e0d4a06c701b781ade0566226c825ed097c89572276219390ca28654464f0194819540698069d01a45d94c3ff889b8868e464f01a600c4486215db901810183e0f2742c402cbc78d48570423404f087ff0605489a81e120cd897b04653830981a6c188608e48ffe04bda12f97d56049c0c3503bd90f18c47d023f216900894091f623e0edb48c1411c91ffc0fff031f0323c0c2212831a978daec0c428698434ca1a691a6c8c9e032801948194e064e065b019800ce806890347034ac1a7e0cce0679819b086da8abb2225a1484148e0a4a0525911b488f20fda039001d081e9407de03f403f290f928ede43e82325c12f684be431a2faac302a186a06fd237ed1bfe8ef661cd01e110f188d46035201aa01e4e86b8035d035bc88f8047e459b149982d201128118e247e1ffe0c9b03f201f980e380e7b03ad01e801ece07da07c722fed7bc43ffc88c28c9b03f201f980e380e7b03ad01e801ece07da18a68f8e87ff03f680e40074203af03d281ede07de03f403f29192e063446fd21bf91bfe8d4606a581aa00d620d4a06b784ae5e35411c91ffc43f92221a23ec0f408f4722008f4a87ff03ffc886c07c607c721f200f928f960715839b81d4e07ac0c6e8769820023ff88800441f03f203f290fcc0e7b03ad03d9c0fb42f78476d2a1fc2c02897b425f2a5250b7c3eab0c35029b8302c251e1ffc1335220303f681ffc440603ef03b7912f684be44958faac302a186a077b30e680f08878c4793a287848e48d9f46a3037e817dc18d28802876c44bda12f97d564f3a12570cf208e48ffe047d01c711c7c07204495c303823923ff81ffe43ec21f0211f011f40e2b438e238f80e408e471a818e2e87ff03ffc0e680f2f03d621ec81ece87b607b7a3dcc0b10092b7d8d04fa0200a11c91ffc0fff21e62207808a808aa047b023dc1cdc8e7b43a001d091d140588123d224ac8452405e1ffc0fff21e101f901f9487e603ad01e800fb431531f1d0ffe07ff90ed91d3c0f3647a383d291e9e260b42c40405d125701aa1ffc0fff21d781f180f9007c947cb4375a1c210e914c16933502392cfc50b100592059303ac8677e16aa1ffc075e03ef01fa00fa0892b02c4050fd2854c37b1b9704714286014798720047658518120009b4089e494284ea82d723ff8167c04600643a15d90b9c2fea0fb40f8e591fabde125b8405e16bc85bc0319024ac0b100b2f05ada372d1b9c8d4606a581a881ad40d66095cbc69875397be87ff90dc40f8c5efa08e4b3f145930ced47cdc2299559e114a1ffc074203af03f290f088ef64793a1e31125609670252091c91b3e86d146a30352c0d440d7f095c897e820023ff80abc0a6a19d5a4c750bac068e468f2347d0d228c9e0328019481954067c068301a580d0006540543a8e1014b4080b422202ab9155e8b3b0bf90fff218183e2c1f1e07ca07cb038a81c560e6e075383cd80f58076944d9816201ffe179e455d815900ac20f7743e22741c38ee18410dcc06e411f2e84f102790279c1e3e87884e6d25dc90dd28dd646eba35181a960d4e03588367c1b7e0df3037f036f88612056607c5229a954a4186408cc421142372305809c84b2208008471456390409825242dc4435810d810dc0e06070501c380e22072103910383913660588123f050a91a960d4a06d78df881c4ec2e8208a0724861d827a87cb4c168038b2157808a08cbb4329105080e14952c6a6142ce44d981ca40ee00ecf03b30383c1d1e0edf02c4109e0485ca47e0bb907718200b0b0d101c040a02c410b1c6fc21c52113405420435250c83554100516bcc29642950295816f40734079781ec41ee40f7302048103016de05ba0767a91e911340bab214d8f97c28548d4b0355021a90a8405e407bb227a885480bea1dd515300aa3219480cdc32b744c384ed5090c05ee6c77089a02c602c6810d4c12e179f04726141a27f813fe0e9e079f03d381e9e076642c410a2180d607a944f53f39a142a27a87e66982e0f5289f728834277039481dc01d1e0edf02c4091f884f0077144fb85dc8a41430edf60411c5189cc24a458f816441cee075807df03efc11ce08ea02c4091f828548d4b06a5036bc6fc40f7b6130a42e82af0111a12ac2eac2ee407e260b4027a81f34c14202af01e05088c425505f507789b19aa7b50ca4066a465d8341c193c04504557210f00a6c401a0802847261142207808a808aa03a203a28101e081602c4090b98456074644f5108cc08dc89f204f7039690e5cbe8e05f50e56844d01ac51ace8d4606a701ba41aac103510d509f70bb92ec4823742d7983e285bc05ff81808180c0b6e05b981620840c07d26108108441fbc89ea210a0fb307d5089f204f73ea1823921bb9841a377e13ee312a08e48df346fb235181a960d6a06e702d6916b685a4275d41fa45d5908001fbc89f70a198c4a861d827a883f837131f0d05421fcf3ec7a0fb1e2d82af0741c4552b14683e841f2286909f707ef2b1e5f53c100516bcc12c02c4091f828548d4b06a501aa81acc06cc06d781b780dc20dc706f7106f10a8437e2424d024d8126e07601217217901d8c89ea20ea02fa9fa04133883a20bea0e9315464a9e8194829f2066e04c38fd3429b805ee05f38d8ed0c68863e02890d42909ac8a1706c521d311a8c14ee13bd4130121725dc882d041b303e103e1d13d41428656f419143f721f450abc1b0407d7a2cbc16b68dcb4373235180d480d6a06fd035c80802847245af217c817ce0b7b431a284b90ba005d102d1028f8144c0afa423f211a0108e090b443f0411a0c02235c11ac09f20a1402d790be40be705bda18d1183c05d002e882cbc0ae0856642d10afaa0b0905a01f4c855e0e83905081e16942805af217c817ce0bea05bda18d11df485d21f31228dc09e43e87079523ec908cc051024bb143f46e5a35181ab60db706fd104e60ab427a88284414b4a1fa372d1a8c0d5b06db837ea0ab418d1168e48be16bc889a02f902f9c7f688b7b431a2322c0ba20a260865117d85f50f9c10abc1d0711510901d0ee48652022326f385af22cbc16b68dcb46a301b041b140dfa2098b63785af2d5c0287e8dcb46a30d8dd0d820dfa02e910868200a226a095c1bc10d50355e175691ea0810081710d505ae462722f5817ae05ec0316038e80e3c0e7f03ae03d181ed607e9076da26cc0b10247e208b22eadf2d5044c1fac89f7711309ea1f2d22cbc16b68dcb46a301b041b140dfa05af217c817d40b7b43bd217486d7e10861e0f0c4e47efa1fd11fd48feb43fb23fb91fde87f847f923fcd0ff48ff65f5ca2eac8192862c071d01c781cfe075c07a303dac0fd20edb44d98162048fc142a481a85dc81a960f7f47eb235281acc09ea1ff483e7973b2840044f9027b81e2e8f266067885710cd48cd7464f01948e3941939193c066a025f224e817d41dea189c85882053a2ffc18ac0721072301d100ec00f4e07b903b7d48fc142a44d9840d42ee40d4b03e121fb91a940d6620588ffa43e8c157836080faf45978e76516b68a3f06e5a35181bf4fd8e0800847142d7301e110d604360437038181c14070e038881c881c1ca47e0a15226cc206a177206a58389d0e488d4a06b3027a8165e0b5b46e5a35181bf4407942af011410cb88cbb464f019480d1c0cd704bda12f973b289f204f70385d2f76386a12bc2dae7fc21c5a0802bfdf20382206c081c0e4720358e4a857f2438a034a3a781e5e0f4f03d4a5dc9284e1ba608e48b5e6029a1808180c0e8a07ef227dc18948df346fb21bf11a8c0d4b0354035a81b9c06b405ad22d6d11be891a275d0401423930125103c081f022a022a80e8c88db5d891772923f050a91a960d4a06b3100fd0bc805e002ee03b19fa4c100516bcc02f42948295808120f7644fb811c1165e0b5b437321a901ab40db61bc105548200a2d798004875802040205c16ec0e8f43a923b19136609f702382237d165f007a08fc93b5723b047245ada372d0dcc8d460352035a81b640db706ad036d8801a8459023f22468122e048c24530eaa454d0157838ee3e63444d029a80a88852c022c8cf042aa45dc80fc4077147c3a26cc7fd20fa642af0741c165e0b5b46e5a35181ad43fee43290622d09e204f2183d0f2a865d8198829f215a205f50efa8a1fa372d1a8c0dfa7fc304014239211c15f8a237e73b28a3f7f6904714627230ec7d8089b304f50fea1163c059002c881c681cee0758079f01ec41f7e247e0a15240d41a960f7b46a5035980dbc0b2f1ceca2d6d1fce8a3f06e5a1ff81a8c0db206fd0fd8c0acc0fa743f9216001fcc8ffb07fd0feb916bc85f205f382ded0c688b477ec10f9a454d015780fe087f143fe0ff785af2fcf57e7c3f9843010391c1d140b6e05b98dc4c1f0c8bcf42c00377d0fb08d4b7271040142392fe4d08a808aa7ce30401459782d6d1b9686e646e7235180d480d4b0351035a80da80db206db836ec1bf40d5a037001bd81acc0daf06ef8fd747ee63f7442f0017707e929248452f01041f784d1a1f6a415080b0034681fb58e765147e09f204f73f6885af22dbc0b742f3e7ec6078a43c8afa3817d43bbe0be40be710ac960185af2174017ce48be6fc2071442c002f9c17d40e2f431a28f990b4441461b0e86c446a301a901ad40dfa0373100e84f9027b81d2ebe8e0e99040145af291f828548b7b46a5814a40a540daf151f07494ff58e969f9d847282392fcc513fc09ff059782d6d0dd086a806d30149913e409ee7d23040142392fc59103c081f022a022a81d1408ef023c0236d0d628d6646a30352c1ad406e906fd03738206a0b5a45ada39ad0b343ec7031a22d1c824c1005165e0b5b46e5a1b991b9c8d4603520352c0d440d6a036a036c81b7606e906ad01b800dec0d6606d78377c7d983ef942070df840e288bea1f638d4e91f34100516bcbee042f00177024908a5e0295040d5081008171f74229c80acc0ade4f52222dd833c2a680a82938f45f38f07917d409f21b0b1a929a340fb517d8e3ec61ceca27c813dc361403c4a1e4117d43e8e1ddd0f561ceca27c813dc0f0f478f2fa3817d43bae16bc860205b702dcc6e262f3e450c860a08028b5e4295029581c4c3e5f1eb7072903b803b3c0ecc0e0f076bb3798256097b85af2fa790b780bff063301c881c8e0e8a07df81fa416e6077044d981621f54c10012a7cd4a67d4c259617fd257c1f0d04f104fb827c813dc0fde478d21e517d1c78b67cee870e079f03d181e9c076644d98982d09e209f704f9027b80f528786478da98052a7a154658f2a140429f20652050b2dd58200216b90abc1c770e838a9c814d418410c7aaaac80a88865205b5a296c19ae215e5519040142392f96908a808aa02c40525046dc3bfd1ddc952c4a9e8dae10ca414f902c0032ec19ce0cf306970c70c3e64f0783ab49d9c480e94f92b6b143f46e5a35181b6e0dfa20e13e58438f34ef923d221ac0b1082ca1ffc0fff02150f8e90bd4071e073f81d701e8c0f6b03ee03f3d0fd20f8f464d82b1c12563e3d076da9aec10bc247e07bfa40d51afc4d01202e858820653a361d880eca079eaf8d6158e8e5a1ffc0fff0467824ac7c488c67071b03ac80f640fba03ef21f840f8c876c464d82b1c09f499fa1ffc3e101f102326df0b43ffc7c3a0e2b7c230ffe1f0c23d290ecc8ac77bff0ffe1f0a81c81f08c2b1c7c228e3e0723a38982c43e0787ff03ffc1e5e07ac43db03dbd1ee60ac7064da39687ff03ffc7bfc8f3647a521d99158e0c9b027d260787ff03ffc7bea8ea7475d01d790ec20ac7064da38987ff03ffc7b4a0f8b03e401f251f2c0e2a07bba1da519362be2427d0720026d60c9f4328a56710ca0065202b0833280cc407c44a7c8f7591ad486b646a30352c1a946f960802847245af2f6cd1a8c06a203670f1a50d648d6646b3a1a901a960d4e037901b440d8004c142612f6e00822894f1edb02ded16ae84b604b50aa5d1916091e144f0b5e44b71f2284a7825280c7817e208e486b1035f0367c11be84704261211787af80b5742420413509181eb90a4d0ffe1e9e0f67119360c97032503f680fd01dca1dbd0ffe1ea301fb01fb40e3f07dd81fa00f828ede55f12f4d410ae085a03272327d0ca28c9e03280194819ec067c034c032fc19940662069d053e47ae286a246a301ac41b96f16208e28472459d024683fe6047e4293223f80a1404764445848987ff0f52115760abf03e82f56c1fb68b2f1e34a1ac51acc86b446a30352c0d500dfa06e701bf016ae8c4b4313219109e6c3ff825ec130e1e34a1ac51ace8d4606a7037e80d803d4d0f2e03eb9165ef0ce1ffc04f404f301e3125fe3c9e28548d4b7a7b0ac70a6184ddc0edc0ed70a152f4d41a960d4a06b33c6987ff0292809f4077003b703b79158e8e261ffc0d6a435b235bd1a8c0d4b035401ac41b960df306a5037fc79f23d24427d03b79158e57961ffc04705e8a84f307a3cf3da0c2c18d2158e1be505ad22d6d266a077142cd018d10c88312e7a268ac726ed0ffe03f6038fc0f828ede55f12216825ec064e4328a32780ca40cf6033e01a601a7408b717bc84c3826ec878c47d722aec157e04f40f2e07d087ff0292819361be51dbd0ffe07ff82eac7934077003b4a1db81d9e076c03b30383c1d1e0ed7076f838380ed08ede55f12326c158e092b032721945193c0652067901a600cc40d3a0a7c8162048fc142a4bb90352c0ee28d4a06b301b780dc20dc709870edac0802847245af2f274165e0b5b46e5a1b991a8c06a406b9835c878d28a3f04f9027b80ec88eca5e55011f9795608db445b0104576e40ed645a30247d109c0afa42f910da8234bca38238a23f8639a0476596d2d430142eb4aa080284640463015980822853215bf04f104f30c1e876543ff81ffe3bef03f603f681c7e072003af03d281ede0fbb03ef01fa00f9287c142170215c10b42be243272327d0ca2892b027d032780ca00652067b019f00d300cbf0665019881a7414f91e33a325c0c94063446fd21bf91bfe8d4606a581aa00d620d4a06b7816200802938108e50b5e47ff0f1481fb685de05e302c6816f686e946eb235181a9606b106e581ad811be8470423922cbc08b2134116af0401423924c38788c3c4802c4050a91a960d4a06b3138186b523519da5c3ff815760abf03e821620780e078c427a079701f5c8b2f0d850f0cd1ad486b646a30352c0d620d4a5ef30471423923139783c8d665e0d8352c08c40dce05aba2ce80b440b46031a211f918d408fe0317211d91116050e09130472446fad5c4238411c90d648d6643520352c1ae406e006e702d5d0b440b46031a211f918d40508022c8242d4df6855003020ae69e01235a91a8c06b12981130308e50588045b82cbc08e086b14359235991a8c06a406a5837e80dc006d106e702d5d765a0634460d82a7c57343ffc19360bba02f082f28776c8abb0563815841f1607c603e401f281f2c0e2a071583a9c1e6c07ac07bba3e5d0f889017442d0af890dd28dd64376219390ca28d4606a581aa0125604fa064f019480d6206be06cf81ad81a9e0cf6033e01a601a74130e1ddd213d013cc0788478faed7ddb543ffc3cb80f8a42c41a308200a2d791ffe3b9d42948295c1c4c0f2f03d621ec80f6c0f730495813e8774a8588119d142a85978162028548d4b0370837b815bc863a183d0b5e47ff84cd476aa85bc05ff81808180e0632063301c881c8e0fbf07cb23e191fbcabe2432721945125604fa064f019480d300d3a09870162076d63b70078d213d0165e0b5b46e5a37391a8c0d4b0351035983458307a03ec21e510b0006140c430b2f045b84cec2b8410055a8811ca284e35aa08028472446d2116008b4047e4208a287c12d6125c592285268200a11c9118e08ca023f21045141604a60293213b04bf4100516bc8fff1da4a206c1c568b7b4374a351812560dcb02c4137687ff8ed080f8c0ea7079b013e80b105caa76748e9e07590d3cd12560d7f46a581620a1542d7916f686e946a30367c1b963b32027d3b2f823921648164c47fe4c06058848fd047245a50322c676411fa6d8218860802847247ff03ffc103c081f022a022a811ec08f7073721d000e848e8a0394a326c158e23974495813e8202e88da4374a3518358c15086e720b0e05af23ff81ffe3a961d782292819360c97032503f680e40074203af03d281ede07de03f401f251dbc863446fd21bf91a8c0d4b035f01b581a940dd61d249f1c85af23ff81ffe3a9e1d6d83f680e40075e07a503dbc0fbc07e803e4a3b7948fc142a46a5835281b5e3a491c438b5e87ff8eaec759207c807cb038ac1d4e0f3603d601da517961e34097084b5425be95dc06a583758ae5cead11c3e0e9e079783d1c1e9e076645e584b991a8c06a203748ea81286436be08e48592075901ec81f7407e109c1076c85af2e90c755887b607b9816e846e6a47e208b0b5e499a8e51c16bca47e0a152352c1a940daf1d5022dd8208a8e5a16bc9035710f0401423923ff808a808aa03a121ca517968e3208e48ffe07ff8292c0a483a88447b023dc1cdc874003a123a280e528bcb472d0b5e47ff03ffc74e007c603e401f251f2c0e2b075383cd80f5807694af5a5ca80d6c90c54f1a04b841a96238f02a5213091bac974a1ffc3a67479781ec80f6c0f6f47b983b3d17968dce1ffc3a581d3181f79d2a411c974c088fa748704725d23a1648164c0eb203b6216a9179696761ffc0f4a43b322f2d303c2d791ffc3a4707ed01c800ebc07e8076f28bcd48fc25a445e382ef85bdce90c747e8e8f45e5a302871f0391c1c1e8bcb471322f3435b2352c1bac13351d1ba1dc117969692206a8c1612ec09b3042f0216c71da149843272327d0ca28654464f019400ca40caa0335033c81a2c06980677819881a7406911ce6824ac1ffc0fff1d05a292819360c97032503f680e40074203af03d281ede07de03f401f250f82863442b137d087ff03ffc739c0f8603e0a1f081ef60e6b03e001e641eac0f77438a01ef80ea40ac71c6d253e428548d4b06a5035980dbc06e11cf88e2647c3c16b916bc8c3b04f504c385e7e39d944f7027c8470a8f1e4787ae4685fc08b0643020303c15ce0b2f05b5a159817340ade42e416018200a11c908e088df4597822d808b20b5b4208a372d118c99166e72e72e0afc230471b50ffe07ff8e69c0fd80fda039001d080ebc0f4a07b783eec0fbc07e803e4ae36929f2247e0a152352c1a940d6606d781b785dc68bab1cd4a27a8261c2fc747ff027b813e40f275c81878c87ff0e2207edc3ffc72ba0f8b03e301f200f940f960715839b81d4e0f3603d60e36929f239971c440f978239227a8261c2f3f1cba02c1973061579481aa1ba51bac8d4606a581ac41b9606b602382237d16b48459268305ae462723ffc13dc09f2078fa1e210c282fe043030303c0c5c8b6b4286025797a0c3ffc15fe0f8a5cb6227b813e40f1f5c8d07888239255e5206a86e946eb235181a9606b106e581ad808e088df45ada119009084136080284725ca4a2078103e0454045501d001d1408db4358a35991ace8d4606a5835380dd20dce036c040d497242d79728c86026e2739421c9e2387c165edfc208e48592071b03ac80f640fba6fd50b5e5c7ea27a817b4e4ca08e486b606e702d6d16b48b3642b1040145af2df8448fc142a46a5835981b5e06de1c7908e251756103543ac01d8071b494f909870e41c08e0b91911bf063446b52168890ec18217f0411c9159c0b2f022c822dc160c8b5b474ba2b9c1b96856606a304cf91ad40604023f2bf80118e1d3213dc09f203a623a5d5fc08604030402c1915ce0566267d38fa1c7cae2207254e2207ebc100516bca47e0a152352c1b5e38f04294814a8547c8e250bc80ec6206b0ffe07ff821ac1c0c0e0a038701c441c548719071d838fd0e4426bd0713a15881936092b0819040d497143ff81ffe14984327219450ca88c9e0329032a80d300662069d01a44713c84f104f5013c813ce218704958e2c071620f8603e0a3e1d1cd607c003cc83d581eee871403df01d481e3c8f0f4563840c82854977206a5837d8e11cdce5c56c3ff819340c9b1fb70ffe07ff8e2201fae0fdb47bb01d181f2e8fde07e301ea41c940ec60819040d4a83c162070963839464d024ac1ffc0fff1c4403e180f828e6b03e001e641eac0f77438a01ef80ea40ac704fb840c82ee494626e72e2160a949f9f49cf0ffe07ff827dc70fa386203e4a3e580bc856b20802847247ff01150115408f6047b81d000e848e8a0238248b50bc806b146b321ad11a8c0d4b0354037e81b9c06fc05ada312d2842189a177605e216f7040145af23ff8165e0a5e1bf082d6d1b968dce46a30352c0d440d6606d7811c111be924842a5222d80850052a02f201d78208c16b9189c8ffe07ff8e09d17fe0600030081d101e9c07e003f501fb10f948620464d82b1c17568dde1ffc0fff07eb83f6d1eec074607cba3f781f8c07a9072503b181f0e8c9b0563824ac2064103546ef2f3f0987018850c448c1f03020db040802847247ff03ffc1256377745550de996daab7391b898dd1c08e48ffe07ff8dfe40f8c07c803e4a38ac1d4e0f3603d60326c70020b5b45ad216600b320b4602d1137b86e5a37391a8c0d4b0374840d44e7c8a762b97047247ff02cbc14bc37e11bf80df69164e370d0fbd0ffe074f03cbc1e8e0f4a464d82d6d1b968dce46a30352c0d4406e906d7840d5771c100508e48ffe021c010e80e408c9b271f0ffe1be4a292819360c97032501d781ede07e8031a237e90dfc8d4606a581ac40dac0d4a5f8f04014238a11c916bc8b5b499f2372d0dcc8dce452b835180d480d4b0351035a80dc00d6606d782b99151e88b6022c822dc15e40a77023f2237d0822848604f703a5d08ec874c42810309d0da43ff81ffe0f8603e0a3de91cd607c003cc83d581eee871403df01d4819360ac7123f050a9165e0b5b46a58372d0dcc8d4a06b301b841b8e0d460352036c81ab40db6054d0de0415cc8554445b02fa9b0b4100516bc853202988104516f688cb029f0236d0adc15f208028ffe07ff8dd3c1f0c07c147bd239ac0f80079907ab03ddd0e2807be03a901ef119360ac70a1fa50a9165e0dcb46a5835181a940d6603708371c1ad4375605732236d0a64689e08028472445b011640822847e446331518200a11c91ffc0fff1b6aadce46e2637444455839b96e1a1d0a1ffc373c4597829786e4e8c9b07a501f79b9543ffc0f8c0f366e6b0ffe07ff815900ac41f260802847247ff8dc4c6e548c9b1b95a10e00874138f1c57370c6e050ffe039001fa1b814100516bc933e45ada295c1b9686e646e7235180d480d4b035101b801b5e0ae64547a22d814e40a77071736d685af23ff81ffe0c0707ed23e5919364cfa16bc8ffe05ed81fa11f3e8c9b05390168416b4921c67810ffe07ff8dbc40f928ea703d601f1119360a7202d082d691b968dce46a30352c0dd210354e7d0ffe0597829786dc88c9b064b819280fa086344539037e9151e8d460dad040145af250a9267c8d4b052b835281b5e06e10547a2b9914e40a77045b03aa8208c3ff81ffe0e7307d723e290fac07d807af038bc0eac0f3b03ea0326c158e0a5e0819050a9206a0d4b06d7854a82d72d4d080c4d8cd6c7406526c770a1a2633067c530b867e8447120f8a9e87fad29f297ea6d600966498ca286809a0483e0c2404e86a1504004238a3ff81ffe36140775a3e1d2a8c953d0329053e419760cf30685034e8157c130e04532114910f4043c023b22218121e080b428f21939131e9da60800847142d7231391ffc367544fd027ec09fc0f4b023a018a81dcc8efb54f6ad96d6c66866a45af812780ca40c9e0338834b80c9c04c845fb810f042bcaa2a080085ae46272d8f90c00060102d802d980fdc8f0a477ba188142c63633434c21948193c0cbb0331019c419ce0cf30695034b80c9c2a2f4f530471462723ff81ffe363e44fd027ec09fc08e6031403b991df6b63354f6a19480cd486710673834a8193c0bde032701a38132c84c9421e06054200c888709a3361403bf293947c3cd8d4238cd8cd1434088a41c105f20b00a301833106415b18410010ca20cd748d904714331019c4a4fc100108e285ae4497024bc09300704072583a681d5c074844bd219a919ac8c9e0328019800ce00476443d0281c264424e8640212fa08e4889a65bf040142392d4e86a86356944bb026cc10bc35fe440d821ac10e4043a07038392969e89772437521a900db834f942d090519ab12d6681d8c072407458d7086bd084f20795224ac6bd60be719fead6851a8c0dfa0380018d10a205b8e0b480b4705f3b53585af2162017d405f205f383be92c028b9a02e8817400ba429250a7c8d74d0b480b47031a237fd276a86a806b7a2f399fead6806b568d4606db837e8245e8aba4843018d10a2004420785a3ca953dab5b90256124286c52362d1a8c06a406fd82f9c0c688b471ad5b3f282002a7b51114066a466ba32780ca4064e0339034ac19760cf313d38a7ac44f4d6850a4022f346b5a35bd0d4806a80380837fc2dc618d21b96d12a0d828d8646a3035381b960d6e68bf040145af22edc6ab21772424d024dc0810081705f382c3c08e4889a0495850fd28548dcb46a5835180d5406b006b301b301b560d6a06db837e810d4063445a3827dc245a84705ab901500157489170467230b80a20277a08e48464278d0d8a46c5a35180d480dcb06b588bcca1fcd58d10d60e0707252383d1794d3d26aba0bfe596c22c3c0e480e8b69e9354c03b8a3a3c2ee486ea46eb291f90d480d4b062381c040dfc0be7031a22d1c23408a260c8d0b5e45e502ee80bc20ec605bdad3c40dd28d46684f0bab05ff2d4fc6a7ad3d210d6353b0e490e070745a2c3d96c430ec69da85a105a38d40da8b4d45c31a431390c4286224308b39e85f50708832e232ed193c0652069b81a68bdcc100108e28c4e5a83a54696a0a8611032905ec00ce20d3a025f218b9509685040637010d810de265a0b104ed617ce063446fd237fd1a8c06a806e5835bc45e60588287f09b204d9b2da8627233cc1a744a362f70228f2a3517b80bd1951a8200a11c910d60872021d0381c69e8b4f94352037ec82b42d791b5406dc1220a174455bc8e5d23d4100568542d7a202eb3b81bad0bfe42c432d8922da2d7917563449454b82f9c68bc34651a6aa35181b9605f202a702f3d0b5885d0029008bcd1ad68d6f435201aa00e020dff2411040042d7231391ffe0d5b06b5036dc0dd20dfa038008bcc0c68863e1a4ca10a810b40857042f01ca01c1c080b4327219450ca88c9e0329032a819e40cf6033e01a600cc40d3a0348853e4261c062e5a5308d040c4486215a5023028089c0b6b429702e78543413c413cc04f4076521d910b104c2a189c86224310a31bc183e051e4285122f823922d7968d28b9a02e88174025800aba4917a11080a140a260289011f922d288fe041d82fa83c70346d1a40a38390e14b46a1c35347f02c43370820023ffc13d412734bd80a0d80ca404be4a7c8196819760cf3069d02279261c0826043da263c28f41ca11cb68e5744f5262182f90bcf85af216e016ec2f3e0ddc8ddf46a30352c1ad40dce1179b44a9a2ca3518684eb3ff4215342e8200a2d791ad406e911798405d0932049a19ffa10a809f4097e46bfa352c1b9c054e0b59040145af2d0890854085e1a11a2ee8684a342e46a3035a80da80db7037488bcc156c855c480ba21380932049a02a0213e81616097e4916a119094ac100516bc86be1a13a1264093404fa12fd101759dca47e8200a206c835c383d9fec100516bcb408440d821ac1c0e1051485f81b711b748e0f435203538136609ea037501c0817d405f219fe21c2516f696e345cd014484ec0385a16bcb3fd45dd0178467fe0b7b4374a91f91a8ccee61c14072667e333f202f902f9c0c688dfa46fda35180d4806ee036e05a3c5e7c31799f7c25d80b10cde667cc05f219e9a35181ad40db7117985a3c67bc50aa0be433d359ee2351820da8db706e725a3c1a960ddf179f047259e9a35181ad406d406db811f9144c10a9245f0b5e437702f3d16ec168f46dd2455d1a9c0a26038116e3844d0cf011a8c06ac036d0372c2544906d05f5044186db8ab6880ba57f46e5c982d258690174afe8d9f99db120786a581bf8837c249c851c11c91d6408f3240f0a0b0a4d076a42af0ce7514740a361223a16b9189c8a6a0545a91380cf88621431123278184c06110347034dd7cec302831748a190a1411c9202e8bcb0374a1ba91bac86ec46a301a901a9606a8035881af81b3e0d9706e501ad80dfc0d4f11798cadd09e209e6027a03c791e1e8b0b095c8c079118e11a0423f216a514160c8b0a4d247e19b8237e91bfe8d4603540372c1ade22f326ed3256196e8cda923d411c9122e0448248d0401423922d7911340bea02f902f9c0c68892b0a152352c1acc06ca0370837b81be433271972acba10932049a049b024dc102e0b760747a13e8208a9e3603ab2168816b48dcb437321ba11a8c06a403540356c1ad40d7306c5035c81b4c0b2f1998048bd09ac052642260ccd408fc8464123f04590505811b9183c0af30ae10472451f0289808fc845904e50242d183c0aa76391040145af22d1c287e8dcb437321ba11a8c06a403540356c1ad40d8a06db81c001ae40d9b06d30cc28206a101705bda5b8d0ba20a3f051302ae922d2884621f5040145af21268126c0b760747a2cbc09f404725977a28f8245e84d6197b011f90a1288b702372231c08c8187208e488ee050581164217a8c1e054d8ae6823921499144c0512023f242f508b243e6206a1017196f076883b523aa880bc1198fffc68982f809bee1096225a120c110665ac1daa1364242e45f503b1d0e92405e1bcca30f202b1e36076b224ac28548d4b06a50371c0802847245af217c817ce1601431a217400ba205a2057d2491c16b488cb06e5a2cbc08228d460299035a81b64047e454d021f82aa42cbc64e832b002c4090b948fc2480648309b302c4091f8490007bc45f50ca9d1dd6953d29f304004238a16b916bc8c4e47ff017b817d405f205f383bad16f686344ff5855192a7a0b9a031f019480cdc0671067981a001a0e0d2e069d0261c470805fc0987018b90a08051e4ae4226591276049e043d02dad08ec868e4348a222c09100c9e0655015650cd4065404bda1084405c100516bc8c4e4294829580b740f564587090b948fc104544d98c9580aa885ee05f502f9c10ec0eea431a27fac2a8c863e0329019b80ce20d3a04c3818b90a08265a0db48db646a301a901ad406e61179900e82002605512b4068e4405a3278104c065c29530c9e032931528200a2718094c137c11b510170ed10846123f0fc707e5838dc1cf40eb3079f83d981ece0fb315fa03f396068315618fb8c7e45ef08bab18a983b69644885ae45630158058f08f7e43e722d7d0c1416b950fe294945af8c80c1efc90354375237590d480d4b03570362c0d840bea05f383bcd098806344aa3254f45b0806520a7c83c1919760d0a0289026b94b5204420adda1219228415080be458060cd4866c464f0329c0d1c0d37069b04c39714c26cc62a63b6a0afc31d558f9a26cd777cbde117562eef44f7027c80f248f1658f32b9bd095814f944bda5374330481e908e295464a9e824e80a0206520a7c819b80ce20cf3069d0261c261c04c8428f221e89a94b509629a0eda44d98c5b50a84058018d70faa822c8167008800a0e12170511123f0472423722b9908c8059c08fd04004200a16b95b08a9ed45af812780cd48cd653d3832780ca0064e06558202d0824043c052d81045082c88cb567d0b5e462722fa81de6a2a20aa3254f40f9c86520a7c833cc1a74130e02f902f9c2c02863442e8018f81696062e4282014790a1406464380a1a901ad626e41151055192a7a07ce4329053e40cdc06710679834e8261c047245af231390bdc05f205f3858050c6885d0031f02d2c0c5c8504028f214282740122f478b23518116e06b106cf811b90a4c8464425f0401423923df9206a86e946eb21bb11a8c0d4b035401ac40d6c0d4f13720c55d62b6845a022c14c7878b217b817d4254e1de713b6080304f104f50c53476d413e98a6c1a60bd1429ec0b4c0afa456d0afb98248c1751756101745e582ee80bc206e94375237591bae86ec47bf235180d480d4b06a701aa00d5206b106bb81af80d900d9f06df837ac1abe0d7b06c58365c1b3c06dc035b01b080dfc0d8f06df0353c4dc8279417cd84ae461f28abb02b001f39622008df446d2aa5909b00f06445b0100508e48411425a0116408fc8511044789af8200ac3f408e0aa9644d9028e81de6b1000208a23281196079247d52185014d4244e0c43094a043f814c841d410053a1e8472446313c68200a11c954fc30d6582081370116e0470446d2aa580f9cb0de1871a212c118c04281569811f9141605264513a322c55d4100508e48411446721299867c100508e488cb02320104508fc84a6050589ca878b226dc60f6079257bc8c3304c303eaa122e097e556984ba82002100508e2847247ff82b385ef20faa430a0858c613c08da422b01164116c047e4208a12180890083b156983c19142c30a3428d04c390c900d37469d234ed193c06520655019900d180651066382cac10168476443b84828238a18855cb686984281116282002100508bc308a0987018850d308c9e03270342c0d120aca0575a29bc101684120208a213c12fc8bea12ad05ae469ba1a711a748c9e0328019480d30068a03430347c0c408aca060784858575cc1d008028472446fa11c1119408c75f87040142392bde40acc3066046d22328118e0411423f214c80b38057245f38c1e8200a11c908d40459045b011f908228a1f04b584ee85af2bde15a8484d804d909e511e0c8ef346fd21bf937aeaa7d06a30352c129606be06a502ded2572096a098309e6027a01e491e2cb04116a12c02139069e52202e86e946eb21bb11a8c0d4b035401aa40d6206b606a789b902572c04e085430054278827a813cc04f4076d21e491e2cb008480ba1ba51bac86ec46a30352c0d5006a9035881ad81a9e26e46027040142392236908b404580208a11f912d60a1f04bf213882774100508e488b7046d22328118e0411423f212980a64087e10752d42497fa4c313ca4c00c54fcbde217562f9917ec2bbbd0b5c8c4e44d9852610c9c8651432a232780ca40caa04f7027c80cd40cf2034c019881a74069103c923c5929f2130e17f02303c0c0c0b6b4317225780a1804bc426f051e82d7230fd4df68c27050302dad314a093f09792fbe076d221781efc90354374a37590dd88d4606a581aa00b1406b1036b01ad81a9e26e4046fabf042384232c08c804114457847e8200a4921116c4c6a0b5c8c4e480ba2f2c0dd28dd6437623df91a8c0d4b03540af890d6206b606a7819390ca286545372032780ca40caa034c034e80d22130e17cd818890c42af7907d521844184c062e46050b6b82bf01600ebf42aec158c056007bf21f3910bc085a15f123b690c9c8651480ba13e8193c06520374a37590dd88cf6033e01a601a740d4606a581aa0261c06b1035b0353c3cb826e407d522c28d164bcf508542f4617b5a2b181efc885e076d213e85a848c8e05258b7ed3ca4bd4510bc2be2476d2194509f4065216a121988191c0a4b13ca253e41bf486fe4e4c26f5d1a8c0d4b02bf01af81a940dd60260a2fa85c183bce1efcaf4916a12292c4f2886fe46a581628ab8c29283c68058a29df12f607bf22b185e7e2de91db504ea44dd851e899824bb8a4c4bc1d092014f9433021989193c06520335019441a3e2f131794a4c7426600eda427d0b5094f289c9842bf2ea4978c8b5090a42279446fda1bf91bfc86a406a5835381b160dd606c30bc685d583b6a2a7a81ea09f409f2076d23c5929ec986a12f70abb0563015805bb60f7e43e72aa58480e0eda427d0b50939309e525dc08a4a177c22aec158c056016ed83df90f9c9d07027d027c81db48f165154ac788f1a0bbc45ddc84fa076d22ff90be4b1925ddc85da027d0eda87bf2bbac09f4ba8a0afc149505ff237990de88d4606a581a8808028b5e5276273e96a1232380a420a47052589e511bf48dfb437f237f91bfe8d4603520352c1a9c06a8035c01b581b160d4a06eb036181ade2ebf56ed8bb0c1efcaea442bf157082ed03b695d542ded1e0d05ae57500bac115760ac602b003df90f9c9d070e3b85f00450c05464311217105b5c2d795d580eda543f90b497550b96878342d7917d405f2026202ded12d4135a1efcade8076d2a1fd4aa415f85d022e9c0ab80f7e8200a11c916bc9c98076d2b9ec1e0cab0703e722fa80be40ef3426202ded2a8c89ae426b212e00ca404420225010451976089e423f222d810ec9e5e158c056007bf21f3939302b071db52e6f16a12292c4f2886fe46a5837585b248ac602b003df9560e1f3a08e289ee04f901e491e2c8a160256025ed0cd48cd7464f019480cc00d37067984c380a3c8501028104af4909cb8c028f4b509191c0a47052589e511bf486fe46a30352c0d7c06c806a5036381bac2e464563015801efc87ce554b1c9896f403df95c4e94f9433021989198e9c98495c832780ca40caa02bf01a601a3e0d3b10b1a91950c08232a078b24b25709433c919e68c9e032901a381a6e069a031128ca8310c726125721bd742bf0130517d40ef35708233c919e68c9e032901a381a6e069a0311218850c08232a078b24bfc116e04dc09cd040145af2b6845b6a2dee16bc864e4328a1951193c06520655033c80d300d3a03488b6840c44862145bda8ca8129c3c5a15760ac602b003df90f9c885a15f12193939308c9e067b019f00d301e5c44312ddc497b03df9158c04fa16a12b79539049e525a84a79446fd21bf91a8c0d4b035f01b581bacb66e5bae8ac602b003df93a101f3a5ba604fa5a850cf3069d15bc8647029284f288dfa437f235181a9606be036b035281bac2d9b07bf24c750d1c8d1e468fa1a41193c065003290329c0cb80cf20673033bc0cc40d3a0675853e56d74253c129c0411478b225ac0a021eba0f250b5e45f5017c81de68b7b499fa255c3d7e84b6028a014040f24931929bd04014f5fa25b80a02041142530f168200a2d79218e105c42f902ded12dc05d44cfb053a08232d8b4998217680d228caa032a052616c34b61d10bc0f7e42c5150196c2854c103d417c96bbca7b52a8c953d03352194829f20c9e065d819c419e60d2a069d01a396a74100116bc8b7b45cd02fa850fe8ef342c1016040bdc29ed5151055192a7a066a466b2194829f20c9e0328032ec0ce20ce70679834a81a5c0d3a032701a3819560cbe13d38b5391016849e021e0296c132e841642808281c457416b9189caa2f05b5ab4f912b6051402820aa2917e618ba08b4045826fb2a7e163e03c190be4b4a60800a9ed4aa3254f40cd486520a7c83278197606710679834a81a742a2f032704c381016851e4443828692284140428f42d7917d40be70779ab43825c22d1507bf2984c5a381530076d24b5518348bc1173426e1096a89a103c6826c11db50b5e4a4b22e684dc22684076d221793b5411c916bc8abb056301580153e055102a903df90f9c84461660210a810bc085a042b8af891db4864e464fa19450ca88c9e0328019481954065c067901a6019cc0662069d01a4429f2130e0228a21e820568486050d0b35c16f6a6e1166d013050d7c8d7e46a301a901ad40d7213722c7e84ab87afd098c13460b5c86e946eb21bb11a8c0d4b035401af80d6c0d4f0260a9b9012ae1c8044d3a13450afc05fa026302dad0a3ca1f904f32aaf85af2741c3c6c22a2098e83ea91db4aa96165902ded1bac9c8046a581ad93724100508e4a6e1164584ae4592a8d4606b5037681bf426e4031a268b13b08861a0359235991ace86a406a5835381ae406d103600aa5d4c4a0a260208a433423f410050d7c0dbf06f5813050984896e0208a22d8094c6a4a08e486a246a5235181a9606b806cf81ad80dfc26e4031a2aa5d144c047e422c890b961f03b6913d4b1ca10bc8a8a158c056007bf21f3910bc05da58a30b5e563683df9158c2a825503085e02ed0b15c58c80bea0779a8a880f9c856017fd0b5e46f3235180dd20b7b45cd09da91576056003e72741c31169d05560f0b5e42db016f858a207ce42b023018200216b91ffe055e0e83871dc31169fb545b5a194814d622864331015110b0214f90415863d53c7414ba586092b945af2351d1a948d4f43520352c0d500d8b036101bf80dd805f2583b0b5e561321a891a9e8d46035401af80dd804c144b510b485af217c8583686be46a301b041b1406e906fd02ded12d4421a0802847245af213050984896a025a02ded082286e943752375957f6083606a301a901a9606b103570362c0d8406fe026202f9c4602863442b001448135c95bb448b8122846d410050dd286ec46a301aa00d7c0d4f54eb0c3b03260af7d57d60f7e442f03b6913ec0bca558f0ac602f2027dc16360b5e4a4a817c817ce23b116f70400442d0215c405cab2917560bb702f205dc917940f7e4374a1ba91bac86ec476d235180d480d4b0354026cc0d620d9f06f9835ec1b160701035b01b080dfc0d4f15daa124409240a370a7ca19810cc48c9e0329019a81a3e04be503d216b952ce5eea575684f104f781e4955ec2b0703e72158055c22b321e0d2b0e42d72ad7516be2b67158381f3957060f0644ad825ed0cd48cd6466ba32780ca006520327032b80cc00670034a032ec19e6040045f502f9c1de686345517830b80a20080b43232221c0a70042245a58483d117e3eaa08008401450f0ab4d0884044905f502f9c210c84114779a18d112ae04120617025ed0c8c866a466ba2d2c193c065207d521938195c120f453704af8405c279c1e2ca6e4159e81f390abc0a6b155903c19143cac9e56580f06559aa279c1e2ca6e405f503bcd56a62b3d0f9d04004200a16b93a0e2638153902dad31ea849e03290195819ae097a44ad0202d08240a5b021e01045082c88ca022b046e823922f9c0c688c2e0288019190a4c8b4f425f2b0703e7215800b5c8bea0779aa37553da849e520f0a1e15938ac1c563285600f9d047244f383c594dc824720293213100a0c0a0b031a211f9185c09ae424706469493a15f817d40be70779aa3750c68893a061703c591834312a0f2484f2157b0ac001e0cab07157087ce82af0741c31168652065d819882b4481ea0b5c84ac04bda19a9193c068e05b5a2fa81de6849e517105ae45af8257812f6866a466b2335d193c06500329019380cc00cee033801a5019760cf30c7a81f3955bc0f065569a112412e6421a142c207a4200216b9545e2a8a4405a2e6c110e09d7445f120f85f502f9c098824440c6904004545a1519107c082710172a8642788aab555680b165451044602292197119748c9e032801938199e067002590484d080085ae50a5aaa410a6c05c13c590b5e42db2a688223017e854ce114a0f2492c91e2d0eda42790279c0f248f1642f902f9c162c0b5e4e11a37cd1bec8d4606a5835a80dd20dfa036889b9016f68634428809b84293415f8450c98e20a88852c060d022dc2b8c100115168546429b1a31824f02ecc4bd410010c9c06720998880b94f38a9fc1efc8ac6550105b652a9273c45e1273c52a92a6d44d9207a8200a1ba50dd88d46035401af81a9e12b9026128c1c260c182431a419390ca28c9e032901970ffa4233c13ee2a2b45cd0a951162ca98a0cb88c9e067f81a0847082abe16bcaa2854baa9b911ad486b646a30352c0d7c0df306a50189925720b97098504004238a3ffc1db48baf1180a2aec0ac007ce4e83871dc480e8a6b1143219480a88865a065d8198831ea95a2045321939194c8827064f0329c10f686660335019d819ec0ceb047f812004dbc98a2097d0471462723ff81ffea586162c2a1342f9063a85430a6e1151109b903786a6c216bc8d6a435b235181a960df306a50312d25720ba709830b5e54baa2ded4dc8930d1bad047142d723b6953d48abb02b001f393a0e1c771203a2dad30820652065d8198831ea88a6422921939194c888b064f0329c08ec866a0687834581a1c08ff0240812f948ee0b8b02a22151914d40acb02b60b079499224ec25f410f0405c52544de210b416bd040042d72124009220492028e053e50cc086614331227dc193c06500329019a80cf80caf03288347c53160b6b42df0a6541efca9b9076d2a4951766247804bda12f924e6857e03c9260540842049e0c3502e2c1e0c8ef3478b21511143c0abb1378a97694d7a15800f9ca6380e4c0a5d538dc1bc310258707ce0a42d7925aa12e1095c8130512ae299842c303ea9292c84004200a25a8096c096e078321e49082284120405a221c14de046108450b5e54baa71b8ee4c2d79158c296205bda2fa81de6a7b6076d24b5425c2855e1734297342bf0a5d41db4a98207bf22b1852a281ea308226de54b3812f912bc095b0779a61a80f248f06478b228784c1291ca16bc9c8021690b5e42f902ded52c40f7e5180a15800f9ca28645d783b69162c7202308226de425f2257c127640ae158ca51e1276043c044f2222808ec8a0704cba132117bc863604cf851e8200aa4a1170c2d794602a4344f290b5e4248053e52a7a0fce458d827dc2ac442d2524e29461efd0b1b2ac50b5e45f5017c817ce0ef345bda1ba50dd48dd646a301a901a960de606c581b080dfc2794031a218f8525a2ffa0800955744bda1a4512b49da2175605e407e7254c02f609bfa1094152a0a84291a40f504004330219894f248c9e0329019a81a3e18410939a10844bdca4150b5c8b5e464701930192c064907e7218d10bb406fe4bdc0352c0c448dd6142582ded097c85be033524c785b5c10010b5ca89207e72a375093c093b05b5a1a391a3c8d1f4348a741c193c06500329032a80cb8066a0679033980d2c0662032a053e41016a7a7078328c051756177244bda1ba91bac895703520352c1b1606c2037f1086945c012f912ee8bab0c20a255c0d1c8d1e468fa1a453a0e0c9e0328019481954065c0679033980d2c0662032a053e4517e0f0645ff290d41bcc8d460360836288434100108e2a7a70a0fa202d140e043c48cd040042d722d79189c866a466b2335d193c06500329019380cc00cdb033901a381a560d370338032ec19e614f905b5a56880b7c0b7b46eb2352c0dfc05ee05f3818d10c7c062e428201325132e8987421e27a982d722d79187605da0aa325ee00ca40d3a098701889509604be4335232780d1c0b6b42df02ded2c0252560800847142d7231391734283045d582edc0bb80fce47bf2a0d829f2207a4aa325ee04ec006520665819b80ce20cf3069d0261c261c062143112a12c097c866a466d25ec1193c0caa0320819080c9c068e067f0147916d68a0702e10171008ec84ca526f02a290a8c889b0405a1080244c10010b5c8fff024f024ec16d6868e4348a32781954066a067b019f00ca8097b4405a10841514852e4567815a526a416b90cc494f65232a1948171454424f5c8542103d211c51134098b13db0a02c1e0ca73c432601484192c064907e7218d12a2a154646fda37f90ca406a406a7032ec1a1406ae06c583618411884c4050381359135ca5a9023b212e0090c225e3fd60fce4326016240b5c8ffe13ed89ff1093c0b6b4347232780cd40d2605db097b8200231391ffc0fff13e5025dd0cd48cd7464f019480c9c0cae0339034dc19760d0a0a76a28681114089e42292269d08780abe455582fd8101684224317222f818d4079244f7a3b18200a255c09580792430c027bc18968df346fba35181a9c06a206ed01b6017549fa2429e138a8200216b90cc08662464f019480cb8066a066f819441a3e04be44bba2dad16fc095a0405a10f049bc899e113d04900a7ca54f41f9c864c04fb82c6c25c054061efc8bea0779a9e584f369ea24f4e202e4eba9daa189c8ffe04ad049e9110e0a1a044f2269d09a284c605fba31f828f414d04f0c0fce432626f182ce090b93af214d13c3c32580c9218d20b5c86604331232780ca4066a033e0347c16d6984110b204be90fd216b9189c8fff02ed08a882a8c97b803e72194814f40d3a07d524c380c428622430885ec00c5c84be523b8302c12760b6b43472327819ec067c02970a8a9370a72f8a6e84be8976880b833021989193c065203350347c3082555e4bf4951529f326eb4647019300a420c96032483f390c6885da06fda37f90d480d4e06c58376c1b0c0bea0779a13102a2a17b80a7c818854bf40c1f078322ea94c00095703c92490d4dcc5ec21a940daf2bc50bfe46f321bd11a8c0d4b0351036bc4e608401429e010450b144e560b14578a4dd626ef137883f390bb40bfe46f3237a91a8c0d4e06b501b041b140dfa036909bd00f9ca70b05f3818d10c7c0bea062723bcd2a2a15464a7c8194819e60d3a0987018b90a08051e428509b90293428fc17d40be70779a18d14dec1515031f03ea929f205800bd8097e812f68f0644ab9086862724c380c5c8612187f05a608fd0b4b030d24339151207a865d81989204427dd37641828313413c413d40fce45f3a3b182bf02f9d36ec5ec01754895712f70c8f03090621823921250124c11fa0a000522052323988c20897b85ff237991a8c06c106c5037e80c68863e103d2262c098826d044f521fa9365214480a200f0643c9298850fd42c581f9c951502ed053e42f6025fa0921a9144783410a810bc0f7e42c51f9f8707221790d0484b076dc9ad84d688e9b0757a6b1838701c65358c9a184d508e7609ce0579417fc8de646f5235181a9c0dfa06e7a69e9352a1e780f4291ea4d4426a042c7267483d801ed123d49a584d34982e08e4a305031a291b829341f701efea305058720b292ffa1f700ef48edb5182826c84164857e1234084a07cf497c017fc8de646a30356c1b6e42f61cbe0f464c1709761340a981c3d0499ed0fb4892b02c414c28208a14c02a444b5425c2215709ce0996d0a402673267f0fb648f5040144b5025b84c968bfe4f1c010451bcea2fe035203f1c1f960e37073d03acc1e7e0f6607d983df91ae426504215013090b3843360a4c8494099fa11c916bc8ba705ff290cd1bcc89164c8b11fe080304014290098980822a64402392773c0c688bfe4513037992d3211fa08e488ee043f098dc0f9c88af095c82ff90de88d4b06b3011c10afc886611340bfe4859837991bce8d4603520356c1bf40d72031a214481916089602ae246040a9c44b612dc4cfe0802896e05d522128260c1768095812434335219b12f608c9e06538309d30ac78d83e743278194e0d37069b17b984f50279809e80eda43c923c5925aa0434259313351303a5ff85af242d86cfc2ff91bd48d4e0369024ac961c26c817d43b9e12de135a08e4a47a42c902c980b10970e0bb4153d0aa321948197606710673833cc1a74130e4bc10b5e45ff237991bd48d4606a701b041b140db706e781310156c85ac485c214800ba8135a08e28c4e4acd018850c449319428a02868143604764907a18b910f4099f2f7b05cc16f725cd474f03ac81d74939a4b928f2f03d901ed927342c38266a047252e121648164c14400b55040145978297817fc8de646f3a1bd11bd48d4603520352c1a9c06a206d9036d81b5e0dcf02a522a390b54884a0208a20b845e81552105c10461ffc0fff055502af82ac626ba1ad486b646a30352c0d7c06d606a51f1c86e5a37391a8c0d4b0351035fc1b5e7c7208e48de646f5235181a9c0d6a03690373d2bac2d791ffc0fff12b222ddc0b78063206330391c1d1407a607df82dcc1fb48f9647c3224ac0b18047252b7055c51a9606b603688373816b48b5b459b011f9123c0526428022de8278813e813ee09f203b823f791e3485ee05f5095383be43ff81ffe254d427e01cc41e6c8f3e07a521e651256058c0abca27c809e204fa04fb81e190ecc87a945f503b9d0bdc050142bb0ffe07ff895111c3c073003cd21e780f48a18546bf047247ff03ffc12562517128683ff81ffe253503e301f251c560ea703d605ec4bcf411c91ffc2531447d2503929421ec80f7c858c0a84213e813ee076c52888fc687ff0948048f40f6f03e0a3b790b1804fa2a110ffe12888861c485c0f6f07eda1f0513ee542217ce514e1ffc0fff02c703eed1f16a4e61ef7047247ff03ffc4a1288f7073721d0949cc39ae08e48ffe07ff8940511f40e2b43902939838a411c91ffc24e4527d21648164c107d0fbd040145af23ff848f4075e07b781f050b1810320a152352c1a940daf0af124e5408228430029e0152914be2dee0b1890ba2a603bae1ffc0fff03e301f251d4e07ac3511043c09950471462723ffc08a488a64240811d9165c890f48f305ae52630928d261c8c8f069ba34e92f600c9e0329012f91a1e0d1f0c0b856a8200216b9189c8c0e03040302c16d6868e468fa1a45193c06520655019700ccc066a06790343c0d300662069d0195012f684be4a7c84c380c5ca4954310a19080804041e028f2251d131e227a0b5c8622434c21a651a6c8c9e03280329c0d1c0688033602dad0ad48b8b097d040052488202d08282b5a080085ae441582e2c9784309c12bc097b4335219b1193c0ca7033a033b81a6c04da0310a28b8275490b9206a8dd648192352c0d6c8bce0b1090ba18e4147a48ea10020b5c8b7f4309097b425f212b8c08427acbcfc4c39193c34de09ec13c219160a2622a1097b425f225681276202e43602305435512d608ed066043312331d193c0652065501a601a3e0d3b098e95dd85ff237991bd48d4606a7035a81b6e0dcf082888bcc82ac255c26b455190ca4483e0d308d36464f0329c0d1c067e098e8a8b82c20ed684bda61a825f414484d742968128c1382080284724439010e808140e2e42a00ab784af861ec5454741c42cc9841450d0b5e517006fe85ff24e44917c2dad127e12fa096c289e47720be712032149025be8d4b0355035980dc224184200a11c92726241c4165040145af214a40a542a3a08028472422a022acf524100508e4889a1207082c908a808aa04078205810d4236e1c1e93d244d98262c41ac09f747cd14f908a5184131172403471301cd118f490010e0c0e4f463d23991180a8ec447ba854211f5024ac416484014239221c810e60e1e038901c681c8c0e0f472525548272089b304f520f38200a11c908a808ab475f0e1e038901c681c8c0e0f472521c510e12a2a21c5d0bfe46f321bd11bd48d4606a5835381ad40d6606e788f0c26ec8927049508c1527a48e1e038901c681c8c0e0f4725286c00e2889b2115110498200a11c91134045404550203c102c086a11bd184104af097b8200a11c912ec23a9422a022a8125604fa3d511ea64615a3ab85ff2379d0d4806e03d490bfe4ac80c4b8200a8e8d0a4820b2440d810389c1c8c0846f08e26463d063446fd235180dac8e6a1a960daf052f0a8e897006aa851f226082150100508e4a389422a022a80b10092b47190b5e42ea078d02a4c4b7d1a960d6611b7058811c2a3898125682ca47008c7a08e28c4e47ff8164454b4100508e4881b021c010e846ca885e0707a24ac9c1c100508e4a35e11b3a31e8200a2d790a520e2607ab215290dac8daf46a30352c1ad422f328550438021d01c51165e0a5e02a521551236636ba12564b8a0800885e042d0215c1016864e4328a1951193c0652065501a601a740691119288d2c4684871a049593378238a313913f40e1e03a701e581d9692e1027d2313919ea334897b04c3824d4a3380c45092b04f904b7d1a960d66298105ae46272302c181c8c9a463e92f60987018890c42a32a03b223a5c0e180f0e464305ae4627287e40c0c1b1916d70e4603b003dc81dbe892b027d1581918ea31b918292e28495827dca49c3b181eec0e4a03b8a24ac09f4530a1d96885e430b0be705ff23799461a8d4606b522f385af2379945fc8d46051f08981180412d09434855ca4b45795179c21780b183dee25b43a3e0be48bc20dd222ef16f70de646f5235181a9c0dfa0369018d10a4c8a260645908482ad0a9a82392249c125411fa292c2d7a3d4a130a1ffe0ac702b203e2c0f9007ca075381e680f5820bf505ea26cc10bc8a0e14be2a3a1a960dd621690fff116588b4045a822d24563815901f1607ca11418f7785ff83efd162c3ffc459c8ae60f620f72458b226247db81fa916043ffc0f2c079a43d101e98158e898a1ffe22c043d621ed81ee682ca1ffe22b5115e22b1d05dc3ffc456e22b803e4159c899aa26287ff875c87cb42d790a842283456382f9c266a226243010301c44cea2a81153227b849f9fb585d788a41454007d24f16a50d113d4153d3f5b0472514604f310b0007d842d082cbc16b486e643520366c0dc0057045f50241c116e1426450c89be0ca417a10c430b2f15bd0df346fb235181a960d6a06e7226682af071dc14d62a2e1ffe07c807cb05671417e8abb02b0883043e242d79158e133511312301844cea2734a198c4b87ef252b413d4218203e922ff91bcc8dea46a3035381ad40dcf44cd20b30ee1047245ada2d69121484a616bc90322169047245af23ffc16e40b7302dd02dd8173405b61128a1648164c07da43e322b1c83ec3ffc4240857e02c403f1c1f960e37038e039e81cf60eb3079f83d981f660f8e511fa26cc3e723b6a442e0be7058b03f394434840145af288640f9c856005ff24b8425aa0de6437a235181a960d5e06b5037e81acc0634510d83b69269692b90260a2e9c12dc04b60917a104516960b4f041b0233846d427a903e416287bf4859816143eaa080085ae421508769158c056007bf2217810b40857076d2202d0c9c8651432a232780ca40caa067901a600cc40d3a0348853e416d6a1f5428303c5943f20b161f9d131d09870303c09e8188a08028c4e458b03f39263a130e0f5f813050d7c8d4606cb01b501bb40dfa031a218f80c5c8c0a0311230f913cc0c1f03c922ea909e0846602140a7e8200a11c916bc92e110dc03df910bc0eda496a8130909828ba704b7012d817fc841146f32379d0de884a604a5020d81a8c06a406a5835781b360d6605f3823690a12922f447702bb846742c6c1f9ca1b410d88eda84f5010b010ac867e25aa855e17fc8de646a3036dc1bf4106e20a30bfe46f3237a91a8c0d4e06fd0373d09843b3910bc058c0f55058c1c4f04004405a19390ca28654464f0194819540cf2034c019881a7406910a7c816b9189c9330098702dad0c448621428f230280c8418ba0b180b1a1f0f058c0f310b8a097d0b1a1d1705ae4627215783a0e1c7702a3285dd0c00060103102858cbe0416b9302e7ed6080085ae4497024bc0ea8874844bba19a919ae8c9e032901980197614f92b450b1a0ec505ae42af213685c58a8a851d853e50c428660464f069884ad080b849d15c8825f225ed127c84aa425c18d2168c11fa08028b5e4eea24171218e096e02ea0104517fc841c037a24d082a4416b90cb88cbb464f019480d1c0cfb05b5a84c4543c16b91dbe072807070741c38ee0b6b509c82c2c76b416b914d421313aef1d070e3b875dd14d40b6b42e00a8b909686348505847e82d11d0d85a39055842f016307bfc12b8405c169023f4157838ee212405878fd682ed02a2d14d405841f570fff1058a8464422a871e073f882c87c7c3ffc0e340e7710590f8b8200a11c90b5c8fff10772206810d6087204398381c1c160e1e0389038ad1c8c0ac70f9082f9c41ac0e4a4717283c1136609ea1079083d50abc05da0e8387ed516d6849e27a513904aa9054c070b421782ad01c521c1e9eb93c5520de1074a39380e60074441b70fff1073282c875343ffc41c420db505907ca87ff882c83cd426990ca4339e1ffe0e6710590f578200a11c91ffe20be0f5620cd85ff237991bd48d4606a7037e81b9e063445a38b5a87ff882c81c5407360ace282f51576056402b081f11417e89b30e8386104e6d43ffd05a47abd05d43ffc2b3885641eef0fff1059056710ac80f77442f01da53d4478aa158e4b8a1ffe0fc707e5838dc0e380e7a073d83acc1e7e0f6607d983e393fce20a244bb1e2a876d226cc40908de6437a235181a9606a206b5037e81b5e0df6102583f3913d4208f4215021783f443dfa40f80f7e456315718779a13102a8c9530032903c1919e60d3a04d721359261c044204b781479241e8a170f2505da103c82fa8779c16b9189c8ffe07ff855192a7a17b80329053e40cdc06710679834a81a7415c3098701f390a3ca05e4635014180c5c8f16432104e81187e85c217bd04724627218d10c7c062e5027848bd16960b4f07d5211f90b000a0b03112181878b4307c0c34062142c00faa83132312d18ee64ae08e485ae45af27fa83fd28bfe455d815800f9c9d0705b5a61043fde1fb507e722fa818f40a9f02a88805c0c688dfa46fda1bf91bfc8d4603520352c1a9c0d9a06df837cc1b1606de06c30312d09880c1f05d3830bc0c3004d602b301e491e0c94e644dd01425120e2b7e08e48c2b0625a37cd0df486fc46a301a900d500d5b06b5035e80d820d8a037203768245e8d9b035a013103ffc047e4284a2468116e11ba08e488ee0483816a12b76046e4465811980af40972175506622b45047242382237d120e4d06093c093f0779a282878b427a8a98421781efc8ac617fd049c0fcd83b6913661fdf442f03df9158c55ca08029fac05ff22aec158c056007bf21f393a0e18410fda83f393f781fc845f5031e8083006344254a30ac0d788c4b435206fa8200a31e80c688c2b0625a1be90df886a4035401af00d681fa33f430dfa46a3035dc1be6062644e382fa8254427a829ec188b425f253e40ca4066a4ad498f58a7c95c38200a379d0de886a406a581af01acc1fa1420c020d823842b18fcfc12a9141412a60802854a42a4a14c0ae9c7ce43e341f1707e727e441efc8ac6096a84b843c687c721ffe1f6642488124829f286614331233193930065003290329c1a0c0d1f034084c74152c1f400200a2ff91576056003e726c101f549f5646a301a8825721ef50260a25b812d40411478321048088c0c7a0815a18d1394a8536059d0aae8fa002ff91576056003e72741c263a1c980bd003ea93eac8d46035107cd425721ef5098306b106bb8366817ce0472431a27295169c0bea0fa4811c1120e09c60a1304014239210602572895646a52282c1a9606b608fd0de6437a235181a9606a206b3035fce32c136013640f064e7a0ef382002100516bc896e04b502e9c08228f0642090111818f404524917a197116740c9e0adb219380a6c202e172c2dee2b0006264625a31dc18567a9a218e1e3320b9042a0f8a03f3938dc1c800e4c1e4d820022d793db08ac607bf24bd810b408570405a72000c9c86514653232780ca40ca7066f819d819e40d27034c019880cdc0d3a0675853e4261c1ee805bda7bd43d84130608028472435f21b011a8c0d4e0351035a81ace0470446fa241c106c4df6189c85be04a5825381de68f1644d9013d00a3c9eda4303018b9294c8a1b130f132d4ce409b6896a84b8409829ed30f1a8f7e820022d7910b408570405a72000c9c8651464f0194819e40662069d053e4261c1ea505bda25a83d7e84d81e0d04b604b501e491e0c89e6050b051e87ff87abc3d448e2b47239d7885ff242cc0ab88de645a392158200a11c91ffe04540455039b9158e12df46a59cfa8ee7863485cb0b5e852f02cbc56fc100108e48b5e462723ffc3c720f8b07c781f281f2c0e2a039b03a980f340f570ace22aec0ac8056107bba1f113c7a1e4c42150216810ae080b4327219450ca8936b0e370720039300c9e0329032a819ec067c034c034e80d221e4d07cba4c74261c1e590f2e03e29393c863e062f016880c5c9ca505aba2ded1214094e0e5aa1e211a8c060606b5035cc0da806e2061fa4135183e73e614d405800f290a8687ff8279809e80f1f43c4269c4138c11c20b5c8fff031124a700b8814ba3c862d7a16bc8fff0e6d2741c263a0f974e3707200393006264625a31dc172e063446158b7b87ff826c813341dda2b5233da158e4dde09b009b20ee5055e3a131e3349700daf8200a15250a9484290298041184d902fa83be4202d0878265e1ffe1e11472383a280fcc8f96456387885284e775a08e484c2435f235fd0d808d4606a5835381ad40dce06b382d6916b6890a023f2246846fc100108e48c4e47ff874fc3af60fc707e5838dc0e380e7a073d83acc1e7e0f6607d983e391de689b20eea03df93bae842a0ecca216810ae04c24635031dc0a0c05080405a1af90d808f1643272194538dc0d4606a7032780ca4062606b50359c19e40662069d03f3908fc88df4a7c818b9261c04f40463814790a181e4a17ce77560d444ae60be4774a158c12d53afb1dce03e7215809a5c4b506fd415783a0e1daa4ee40726031a42e9c625c11c916bc9c6e0e4004d2d2572843205bda2a7c0aa206a246a3a35180d4806be06df837ac0e02097f45d38312c0c8c8fce498e86c101f548b4e095a2241c14166a4a08e484c2435f21b013abc0d4606a703f391ad40d67098e86c1011be847047d52241c08c811fa080284724215013090d7c8d7e4360235180d480d4e0351035a81b360d67046fa11c1120e047e4284a231808b410460984935b4360211901a9c0d6711bf1a2c1f5512e1086384c287ff875d11c568ac727071c7702af029a8543c75c5158e133417fd0fff07c583e3c0f940e2a039b039b81d4c079a07ab856710eec8abb02b20158413640f7743e2231e8eab42d790d8098ea46a7017281bee189a0de20df328410fff0e37075142816062607cba75291a8c06be0261210a83a10736a08e486a20e8da4ae4120e4ca60de286f246a301a900d440d7e26930b5e47ff828383a189cf40e8722fa81f160f8f03e5038a81c560736073703a980f340f570ace23bf91576056402b0813601eee87c44e370746d1a8c06be04bfa1309174e042a0625873693a103e5e080286a206b504ae4209a84c24360235381ace08df423822318116c10461ffe742a0c3448be1ffe1d0305f50f8e8d8224c751a3e9840432901988a7cc3ffc39fe8e2b456395a785af23ffc17d40e6e0e401cdb86b3046e8200a1190248e891f44270a7f84b50266812fe86be46a3036280998135a39001c980e70817d016bc863442d101448394a052645bda252c9a8c2d79147c0a0f0e4f21688394a0be616f7047245af23ffc389685220523028f839260f974d8206e601f14876949b587200393c8c5e02d102d5d12141ca505bda72d51a8c06a206b504ae4209a8464046fa1ac91ace86a406a70366c0d801054098506b10d162351d1a9486a406a5836a81b8c06b60826a68c108c8085f0237229fc15b62bde0c3406464917a1c051a8c06a406a39c7b89b5872600c689c7a46b52725835b437e90dfc8d4606a583528e3dc2d791ffe1c6203b4a71c031d41c6e03132312d18ee1c8005bda2e9c185604c1431a24ae50dfc8d4b1a9506e94376235180d500d4f095c9be5863d814202b462d5e0cf88cfb464f019480c9c06600a7c98f58e370305c313437cd1bee86fc46a3035380d5006a2036001ad0257208df4df7047087ff86e4113ce04f203c423c7d0a0c0a0b0e11a37cd0df88d460354035a81b2c0dfa035a041350c6888c706170277d09c211ba1ffe1ba14e22213c413ec1b900ed305f10c690fff04958707c384207694dc82279c09e40788478fa708d1be686fa46fb237dd0df88d4603520352c1a9c06a806b5037e81ae406d106ab01ad00a4c8a1f0288041350c688b372b050c4b430c157f89b586f88e0a41a891a948d4606a58367c1be606fe02932189918968c8a31bd0b5e495c86f951a8c06e906f786ff91acc8d67435a2352c1a9c06a8036881b000df805264260a312d13b40c8a05d38c3a85af2237d08e09bed42db06fb91afe86c046a5835380da20df702932312d13b60c8a187513600803040145af263a816f684c24260a20d812dc1046080286b1035f136285af26f0c376406264625a185837a20b7b45cb818240c688dfa437f235181a9606be06a513498374a37590dd88d4606a581aa00d6206fe06a7818d125720c76046fa2bd85abc100516bc85b60617863a818968df3437e235180d5006a2035a04ae408e084c2446fa20d8d13c100516bc8df346fba1bf11a8c0d4e035401a880dd206c0035a04ae416f684c2446fa253cd13c3ffc1f2e9afe0d8203e2912561b9803b4a13e8dcbc27a8dc843ffc372289e6027a03c7d34fe1e2212566e2e31ba94f94331219481a3e622e0b5c936b0da585f0030801a2605b5a4c3817340a6b0daea181008028b5e462723ffc36141a1903c4218180c5c863e031a2166016ae8b3a05a3056d9088c0efe4db104ae43458935c49ad813090d6284b406a3010450dd2481216bc8d4f435401bb00be22dee189c8fff061fa1840184e062e478fa6c2818d406344288014991b3e86d146a30352c0d440d663459040042d7231391ffc0fff0249028ec0a2c05190a7ca19810cc2866246632331d193c065003290329c1954065c066f833d80cf8068c069381a600d3c06a0068f833781a760b6b453582a2d0a888581029721658104e082b022821118130e04c805ef86c2836300c3f463981840317431391ffe0604030f068640f1086060317218f817e406344643a166016742d5e1bf486fe46a30352c0d620d4a345905800bd0229a829f28a8b4ace866082d723ffc16be05be0d48a124009220492051d81464146e14f9433021989198e8c9e0329032a80cec067c034601a600d3c0cea068f8622c1a760769427d04dac35b086040607817100f1085464d0c816007c542d79189c8fff0311230fd0b02058002cb03e29357e12b90d1621ac51ace8d4606a701ba40d800b7b4260a12d81e3e861202f7031cc31741a891a948d4606a581ac41b4e0dbf06f581ad80dfc1a3042190299c355088b70d0ca11b918360464031a241350b44059916af05ae47ff81e2135408b8b0250815110a6c408a189c8fff03c421381137c845604db211b90c24046403172413518d40599060f0ae687ff85f002f400f8a4d1304c3835100769427d1a8784f518dd87ff825d834d689e6027a03c7d0f10892b0233069c411be846e495ca11600d448d4a46a30352c1b3e06b602932287c826c1ac51ace8d4606a701a880d804b2a08028b5e462723ffc343a0622461fa662033de092b0d25235180d4406e9095c868b116f686b246b3a1a901a9c06f20360013090982896e025b010451e3e894a0309017e118d418ba08e28d9f0293214280bdc1a38432721945193c0652032e033c80cc408a64229214791116048008ed04004c7aa19480cb006920d008171914b6202e08e088df422c81190826c100525720470446fa22d8119610461a6e8d3a469da32780ca40caa032e01944198e4b4e1ffe0604060781e21125608b70d06a35180d6206c80238211b909cc92b94233052ac35341a880d8c12b9023821ac91ace86a406a701b240d8004e6497f84dc8238a31391ffe1279429b011100844865c4adb224380ae80c9e067f81a081a360a9602d023218557c100108e285ae47ff8127017140b8b0cdaa19390ca28ca6464f01948194e0659032e019980cec0cf20331034e819d608a642292568810ec0826022301dd90944887b477f2120011fe09bf44db267201f2e8bca338b130e061fa273c28f42d7913ec18ea04bfa25a816f686e946eb235181a960d8706cf81ad8133695eb026a0526820023ffc31ea86520675019e019f605444535014d81f14880b425081e2109b404f80cc9824ac26a208b7029321428332e046e4358a359d1a8c0d4e035101b009a4c3ffc08bc046602748f1f880ba1ba51bac86ec46a30352c0d5006b1035b0353c2bd653061ffe09570c79863d50ca40669067d81a481a5e196f480ba2f280dd286ec47cba35180d500580035f0353c32b212b9027d064a9093825fa08008fff0ca083e5d0b0004fa0cac8202d0964992a44e7012700942097f43c421af91afc88b706a301a900d8c06c92305040042d7231391ffc0fff02108107824f285444adb219710b880c9e067f81a081a560d37054b04c38155e8c3f4643017f1096030aa08028b5e44fb063a80982897f420c012703254883b0208a1a891a948d4f46a30352c0d500df3037f01bb0189694360c4d0c2b0c6904004238a31391ffe080b4259212c514b60446050b011490cb88cba432f232780ca00ca703300336c0ce40cff0341034dc0d28067a054b063f40a3c990402e3231bc0c5c8bf602ac22699167e098645038476862723ff81ffe063802f822638296018ba189c98f8031722fd818fe1562189c8636063585c6865d81988969c1939193e8c9e0328019700cd00452493c81118258c2d790d7c86c046a3035380dd20dfa06fb82ded189686264615818e831a411c50b5c8fff04bb060dd0afc179e455d815900ac20f7743e225f00308018410c3d0622d0ca40cbb0331033cc1a7408a64229249e425a695a20445811180c9c8c9f4653211d9193c065006538120011fe08770333019a80cec0cf6033e019a019d6097b425f2127031440b6b44b322e28314a0f9742ff189c89870147909d030fe0b5c8fff05af829ac12bc1845128f05ae47ff82dad12cc893f04e701e2113e60c1a0313237cd0df48d46035201b180d9204dc1397040042d72194419ae0cfb04bda12f930fe0b6b4939a2e2c0842151208008a6b04af815111056202e080085ae47ff8140030c8865203288335c12f684be4c3501e2114140776424f024ecc33410010b5c893e049f8202d12be2dae08e285ae47ff832ec0cc408a6422924b4d2b44088b0327232990eec8476464f0329c141408ff043b819a80cec0cf6033e033ac0f10897b425f224fc16d68a6b04af01511136c052e42b409bf8ada05ae83472347d0d228c9e0329032a80cb80662032a12d387ff860c82fee3e5e0ac80b0e2f3d0fff0c07860b41eee85e42ff705ae47ff85ff11576056103e225f4d0ca40cbb033104b4d0c9c8654464f032a80cd4067c0348812f915168546453582e2c5b5c20ac545410010b5c895b04ad02dad0940202e0b5c8fff05d585fed17660baf05b5a1a391a3e8691464f019481954065c03310195025a607c442b082c3cbcf43ffc1eee8564058b95e98bf922eac270c8564058715e98238a3ffc2f7c8abb02b2015841eee87c44ae185f002fa68652065d819881a7417cf44532114925a6930e0445819390c448476464f030280c0c08770333019a8128e12fa19f60a8b4535814d8939c11c5189c8cbb0331033cc1a7408a6422924c380c5c888b0310a190808ec84800a3d06984ae0869a82c4179e86370996853d0ab684af1604824f0b6b8987062182d721a611a6c8c9e065381a380cd8545a0b183dde0b5c8c4e4335219b1193c0ca70347034dc1a6c0b6b4987018b91814188a0ca40622469d130e82af15d08505052687ff857f10a84178f4278857a52e54076944f503e5d2ee4892b0374a37592ede5d762bd28fff05d5859c82e54076944d985cb509200a3b0a7ca19810cc48c9e0329019a80cf80698068f825ed097c8fff0bb325dbc2ee40f974ba7a54f4141e1dda16bc8bbf05db8b7b8374a37591a8c0d4b06e581ad80dfc0b5a49d30b5b85af23ffc2ea80f9745df82edc16f686e946eb235181a960d9f06e581ad80dfc052645ad257b05adc3ffc1876153d03bb217d00b5c8b5e47ff85cf424e68b6b4b9d812b812b405be05ad23c7d1dfc960146e5a28780ba00d46245f0b5e45cd16028200216b91ffe127345b5a108417140b8b0311215110b00055e07c5216843e243ffc2d0617291f2f167f202f0fff04bb026cc2df085200af5a35a91ad68d6e46b7a35180d480d4e03540372c1b16070106c3037fc2e0207c44b88818d1168e5b8e16bc8fff05c7017d00c78160143bb213100b5485d20aa3213580ca40efe469d05668b4fc3ffc0abc15c30ae801dd91f1496f902fa063482d116e387ff85b340f88855e0ae1857400eec8f8a4b6fa28f8141e0a0e0b7422d180b44137a209b0b5a46e5a4f151a8c070005af21919171c05d02c030fff0b0c02d691b9686e846a301aa01bf40da60293217d00c688512028803bf91e3e84460256124c8b4c21690168e161545af23ffc2d3c16a146a3035a81b640db706fd041350a9815d205ada1b990dd086a40354035c81b4c116a0293258050a1405d1055ba17d0088407764aa32194819760cf3069d02279261c0876028f2242d0a0204580f110dcb031e0b5b8987168d863d8142016b6904d46e5a35186b542d7916b48dcb46a3036c81b6e06e902a6044b916bc85d1156d0c4e47ff82d1c0b42063447c5231a80b00062e4308862185af22efc176e0b7b4374a37591a8c0d4b06cf8372c0d6c06fe0af582d6916b693a60af6052685af23ffc0a480a3f0b3103e5d177e0bb705bda1ba51bac8d4606a58372c0d6c06fe2be10fff061d8597809f41da616bc8fff04bb026cc2c068b9a02e9017440ba0160d0b2402d691b968d4606d9036dc245e854c02fa02ad80eec95c30f890400462723ffc1134161e03e221690168e05a107c5216002c2a8c6a031e017d016b6877646e5a55191a8c065206ad81b041b140db206db832ec1a7404c402a604c380c5c84d6055ba1844112c84420310a20ec113c8698421e15aa87ff815782b8615d003bb23e290be80b4602d1018d11bf48dff46a301aa01b960d6f0ac18b5b82d723ffc29f286624a7b227c80ca40788468f824fc5b5c2d79171c0b5e45e7a2ded0ddc8d460dd30fff07bba57a5206a86e946eb235181a960dcb035b01bf82bd60b5a45ada16602b0818d2275411ca124e092a209b159c4493824a8209a92d41ad50d4606e58b5b8200a2a390a92841902180411898706228200a2d79218e054a42a4a17500a7804c0420e0411829e041182d202d1c9d4429a80b001265444581678adb42d7916f685f12b1f15464a98019480cdc06712861153d0ada9546864f019480c9c0660065d92d38987051e8200a2268135c84d64213089787ff95b2892495a285d782ecc5b5c11490cb88c9e067f81a08152c2aba1ffe085e2b51080b464f064e8abc8f7785af24b7d1a960be627430b46209b047142af01149114c888b24190c9e0cf9158f4aca0bfe834c234d9193c0ca70347019b0aabc37a91a9c0dcf02cc0b5b890806f485ff237991bd48d4606a7035a81bf40dcf031a22d6916b68b4a02cc904d822c103c89ba840189700df685af2312d0c4c8c2e060b0183096f43ff81ffe156803e4a38ac1d4e07ac0970036bc08028d4a06b3053500822886602a5220dc238455691c3e0e9e0797850c8a80c1108229410050dd286ec46a301aa00d6206d606a794fd8200a11c92726543e0b5c84be44bda127812b62dae17ce0bfe46f3237a91a8c0d4e06c5037e81b9e09ae431a2322c5ad410010ca20cd7068f85469266004be44bda24eca98c10010cc086624a8aa53d9193c065205d7024ec0cd4065104bda257c405c54b10ca406620a7c9527866b8347c2a34933004ad897b865d819881a1414ed4445032ec19ce0cf30685034e8241e930e050d14be82d72335c1a3e133009470b6b82d72198929ec8652024f0347c5b5c100516bc95084294814a80f6407b6275913350239253f02a028d4b06e704ce0a15410051a940d6606d7853509cb43ff81d6412e20ebd047142488124823b419810cc48c9e0329019a81a3e1330097d0a5e0a950644297f047147ff03ffc241e84764223021e8a15c13c8142c04ac04bda19a9193c067406770136827543278335437ed276a86a40243014441b16120f422109ab89e484018200a11c91b968dce49dea35181a96045a022c01a881ad40d660208a11f9086008c611bf13770ee1145725c512b9045b847086e58b5a8238a31391ffc0fff028f21410140e062e423b22228113c8452426302af917ec269a1ffe13861f2f0fde42ed0f8686a70363c26e42279088c50be293c11ca08e28c4e47ff03ffc0c5c8bde0287048304cb414480a220634423f2166808b0415e0800842c275b0b7b496a06e98a190d6687ff03ffc291c07c60a1287c987ff052291c4c0f2f2889047247ff0520908f808fa03902392917d450261ffc145c0a3aa317c0c60059a05ada37391a960df60a3b04b887edc18e831343ff828b60f4a03ef03b791fb6946a46a3035a81bf4136b201d047243588372c1be60b5a4625a19100c6886fe49daa352c12340d4a095c88df89a40e8f8a22a515c28a693770ecd047242c901db126d62d6e206405f205af22ded284c8d4606b5037e8201c863446e7230ac1a960df6189713770ee307b207b7a4f585ff44e7029344e6c6e7c2d6916b685a405a381668276a18d20c4c8c4b460b82ded18564f3627988df646a5837389bb4261c264c3ff81ffe065c034202af845341ad81b9c40b21bf48d4606e59376871583cd81f2e93f92813064427af140b0c4d040042d722ebc1766085e05b5a1a390d228c9e0655019700cd40cdf032a025dd12b4080b421e02279133c132216bc85ca0bf112df46a5837d80c4c8bfe42392379d1bd493e643520353818ee0d9b06e78142512142d6e08e492df46a5837d80c4c8bfe46f3237a927cc8d4606a70283818ee0d6a06fd0373c08fc863445a50b5a86f321bd11bd48d4606a5835381bf40df603690373c0c4c852645ad22d6d19160c760c6906f4480aa352c1bec4f321ffc13900e410ffe03ef22fa87794182831a42d790c0406261fbd043002a4a10a046fc116423f4372d0dd08d460354037e81b4c0634450785268200a372d1b9c8d4606a581a881acc138b08e1047246fd237fd1a8c06a806e5835bc9cc42cd823f42158405c2a3925d81b5a123c0c8b0826a2cdc31a411c918f6090a031a22d28826c37585bdc11c5127404c949cc89978369235381bd42ffa2712261e08fc8b3616b704114433014c02a5410e008744e3e1a8c379a17d41c26165e0a5e05ada49102aa410c010cc1046143448320ed885da0f7d0fff03b4a17687bbc2cbc21622d6e08e088df422c822d808fc88c60823047e431a235bd0d5037fe26d60b2f16b712e1096a84ae4098284c2496fa352c1acc047049af08df8200a372d1b9c8d4606a581a881acc0d7f095c811c111be84c14261220d8109e104609828472435f21b011a8c0d4e06b50359c08fc845908e10a1708ed0d9f4368a35181a9606a206bf9349897084b542572130a08028b5e47ff01264093412030ebd0d4b1b5f091a08fd058825c512b909830b2f052f02b7916b686e0435206e682c90b5b82c703cf897142f685af42cbc1bd4907a16b70887134f05ae45d702ec85b5c26f9137e849c022b0130908e086c046a70d67834721a41193c0ca7033b033ac136c26fa193c1a3a0b5c85d602ec0b6b821404118238a31390a3c8a070282011d90c5c888a032002279098c269a24f6313a1a961ada0d7c8d461bf5047246b5037e8201c8dce46a58359811be847044638116023f42d79259484c24260a353d129c04b6035401bb05bdc10010b5c85d602ec0215c10b40b6b4405a1a45195419521b5e8d4606a5835a81bf40dce201d06d606e581529154c2d6e202a2ffa1afe8d4b037a0bfe831a22ded0dfc8d4b1bad040145af212640934480e1114227a0d448d46256d04004238a157824f2045244532222c1016887708ed12b9095e0401885506348200211c5086c086e113d047244ff027fc29341440186c191a117e108a111411da098484c1425312b58200a217c086410461bcc2ffa12d6104608028472438e039ec0eb407a007b381f681db4847e46b521ad91a8c0d4b035f035280984920912ff040145af23ffc0a520a5602aa07ac8627219390ca2926a464f019480c224a2a08e486be46bfa35181a960d6a06e71150824f04be8317219200a08147a0d300d3a031721920935c2528208c1001083c223a189c8cee4677a32780ca00698034e01885191e4176110e49de0abc044408a50ffe03370339c1a5c48ea080085ae43288335c1a3e080b425f212805b5c302c3114193922c08c9e064781a60310c157814d4125b42220114915168cbb43290cfb861b04f0842f897e8200211c50abc0a6a0545a19f119f68c9e0329019380cc00cbb0405a11d910ee229a24868452466ba194865dc2978547c119057d411b9246a237e23661b9a0bb425ee1ffc066a466ba32780ca40cdb0339034ac241e09860268a134914362fde0802882f02360104516b4921c0d450dfa0380120885ad2237d1b9c8d4b1acd0aba4910a2c2c08c80b5a448fa372d1a8c35ce24368540423501b5116b48d461b970aba448fa15011aec8d4b1b570a6e16d70d4606fd0634866d819c8130c13461a9637da08e28cbb0331120b843d0476823b221e844f41090208c191831a43ff823f890bf1e95094f16f70bfe44bfa1bd11a9635fe125616b20982841812ff0401423922d791ffc10bf039001d080fbc115708be24618165e11a008d7810452364118105bda253c14cc11db4292014880b588dcb4373235180d480d6a06b9011f910fc045c12170401423922d792358916a08e0811f920da8dcb4373237390b940d4603520352c0da80def038001b801afe04c24433820bc2342118c42c20ae686b5235ad1a8c06a4035f0372c1b5406f80380813090b54886708d0816108c641a906db411c91ab691540d5d04724351246746a5411c9234a047e4836a372d1a8c0dfa23450d6f4354037fc17d618d21634466608e486e946eb235181a960dcb035b115085af216a91b968dce46a30352c1ab606e906fb0460416f68bc602e50626844d015001574889644d50259c85f4100508520426157506520cc504dc13950b5e444d025a80ba808961575116b05978100508e4916d023f235a90d6c8d4606a581af81b960d4a02d621490868c41b509f443660b10453e171c2d7a16bc889a02e8017440c8c8aba42890896823b23278330431390c9c8651464f019480d300d3a03102302c317411c91b6e86dc46a301a901b960d6b0836847e8200a11c92224840608948451408fc8d6a46a30372c855c2d7912540b360836a21f820640dcb4373237390dd08d4603520352c0d500dfa0380035c81afe0da60896a28f821f085d005c70b7b8200a43341216882f12fd0b5e444d01490147e0b5a48190372d1a8c0d5b0360836281bf4070005c702ded0ba005d1032302ae90c68889645f70131026b4100508e490f5023f224a820da903206e5a37391a8c0d4b0351035981afe04114865013e808028b5e44bf2172416f685d1055d2212c46fc2a78485c14990c8c05080c69040145af235a91ad686b646b7a35180d480d4b035401af81b96070106a5037581bfe05aa45ad210450b3405200292043280c68897e4323217240ba02dee08028dcb46e7235181a9606a206db835fc0982897f486501060208c100510fc08361217040144230212855d4100510ce41621ad486b646a30352c0d7c0d4a20b910b1210f061c0c8d0401444d02ad90ab8884e112d0b5e46f3235180dd205f216f70db7484606dc86e5a373d1a8c0d4e0374837a884442cbc2d54144029342d790ab88ab6422402e9815de150208e48dcb06f3016b117fc859a02a702ee8202e86ea46eb21a901a960daa036e01c040dfc055c455b218d10890091b0829054086a301a901bcc06ea080b8bfe8495905585f382fa883cc11c91ad406e9023f2405c12540b3605ff216b11bd48d4e1b9f063442620144826b435ad1ade86a4035401b701bfe0ab645f382d1c31a424a8166c16b2080284724207021c80874040a080ba1ba90d480daa036e04145156e85a10a8106480c5d040144bfa1305083004310823044012170be70c690b2f0b59094b04a70509857786468200a11c910e4043a0ab9047247ff838ac1cdc11fa08e4879c071701ce023f441041d9e0e8f081a876885af22f2c0bc2075207ab0b7b8200a226808dc84704485a2328105c21aa16bc85e002ee0b7b8374a37591a8c0d4b06e581ad80dfc403a08008471475983cfc1ecc0fb3203905ee05f5026587734100108e28fff075301e681eae04764405a19890ca41946184c2dae16bc8bba200f0de646f5235181a9c0d6a06fd0373c08e48b5a45ada1668166c063445a5047e82f08b7b8200211c50c9c06600405a3cac1ebe11da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18059 22154 == neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18059 22154 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩, ⟨(sz.scCapC 15 (by decide)), ⟨extraU0, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125)) (b8 : f 8 = true) (b32 : f 32 = true) (b48 : f 48 = false) (b76 : f 76 = true) (b88 : f 88 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b118 : f 118 = true) (b119 : f 119 = false) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 96, 153, 176, 193, 213, 237, 238, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b48 b76 b88 b96 b106 b118 b119 b125
