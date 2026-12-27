import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 114908697043081)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 114910844559497) (leaf 120900256599719085723467916))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 26940786663461) (.fork (leaf 57727112241161) (leaf 57728185999397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128105521160329)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))))) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 56630687883271)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 57729796874311) (.fork (leaf 57729796874309) (leaf 57730333745221))))) (.fork (.fork (.fork (leaf 57729796874249) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668906121))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 51132458688525) (leaf 51132727140421)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823)))) (.fork (.fork (leaf 44535523139599) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 65427317923927) (leaf 52232775720983))) (.fork (leaf 52232641470535) (.fork (leaf 65426781003847) (leaf 47834326425623)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142661511833270045606740120))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 143871470702081848601379020)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123709622460577)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 57731273269289))) (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (leaf 132507057823917) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 136905775325369))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615723)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4309255)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4325687) (leaf 4358455)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292929) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4260199) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4571565) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424125) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4588013) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))))) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a305168fa2265932589102448b261802354904288314412120d090aab87e1416e20b6b0bb587dac2a561f2b0b55856ec180e08fb04038fd426a9317a31410824ac2e56152b0f9587eac3cb61d3b065d85dec15d616070eb682db46c42162d1424822b47a4128498fc28a7c4409317a304a2855143dc9378984b085f9a4f130b6b0bb5854ac3e560c070b5d823ec6f821d6c92c4ccc243cb539898fb6820d44ac20c9490c4c557419293e89958482db25d131d3b05564da2618020ba10b3082502551317a3049585cac1556152b0f9585aac1976177b0fdd875b44d022f099fe08dc26112608429384c2bcc18a617ca9584c32ec6613152b04958a0827a133821065d4b4262e4a1f6d04218310c160616fd064e8ebc42a9e36098ba2858e42a5209190f59826cc3f260c530bd9829cc3e320b989404c5db43d6609b30fc98314c2c96170b0bf6878542d6933f18fb685f7413d13df18aea882c4122a0c8092f8c575473e31e150bf64a7c6748217a298f8c54ac3e560cbb05758581c74821d6c9d78c7db417fa0c43052e82d6279e31f290bf64b3c67c62092a9a78cb404129524f18bd18e3c62dd616ab04838278a41e317a30f84833ac15d616eb059587cac2d5608bb05dd8241c4d020843196888a0252e31f290fce4c5c6100217250b1c854a4183209190ab482a84190228710bc9827f43f3a1f9305a54e1c62f2a17ec9438c20042eda15690eb48d2825f631f930bc94dec63d6609b30fc98314c2f660a7318504f6c673620c8096d8c2bac3e1135b18bf0833024b632dc1063a4e6c62ee21729195882a842fc216191b58c77c44d632ed10f594eac62a5615eb1cc84cac62e5209150550858644c620cc09258c314c2ea538b186408a2c6122a0aa10aea482c63e423f318aca827525e6308010bba87a5446a23ad104ea4ccc610860c431e98c2ff45ec12d319a08833ca6a631d6d065d854ac11d615eb1098c2d243e113e318a95832ea5c630cc1048c898c651a217529d18c28cc3be12a318a95824aa646317690f7c488c655c232d09e18c7cac11f52c31847587c2268631d3b065d8c542706315690f9882882606308010f5982ecc3f261d530bc98582c69a20c8099e8cf4442fda1ff316e8c7e4c2c9535d18b29897463c661df09ce8c7db42f46083505368224c45412ed18fc9828ca6da30bb30ea98582a75a3091515504ab4671a20c589968c5e8c45a308431e68c5c0c13c52cd19c68826ca69a31f2105ca87b5271a30c5305394a34618a609b29868cff04171224e09fa8ce38418863ce1042149d462a563b518f6d82f6c66a31fd504ba48d462eea1e95066a4b5463eda17a306218e9441085295186818795262a308351b484854658a208429f28ce4842ad92e51841a821ac67220a6a9d28c278c3b8a09031128c2ff419393c518e928278a58a327c10bd14d1462bb216829228c5854157d3851840087fcc2c161f930ea985e4c17660c810f908ae463cd21e1899c8c2cac19560b3b0f5d8d646155a156c92c8c5bac3e113991972082d2253231e510ab84c6462e4221918498825c27d23165304a54ba462a560b6a9b48c75b46d42156c9d48c7b9415260a6c9948c2ffc69220b390f9c8213a69230bff0fff87d9c2e721ea69848c5db4174608530aa98314c3aa6178b0ea582134128617ec9e88c20042eda0cd5056a82cf415421f211a50484463c9a0b8b0fc587e4c3aa61ff30f798335415aa17e90f7c4b0463ce634118fc987aca482316b5066a85c2c18a6080a9008c32643ab13fe18bd1820d43f56086b0535854ac16560cab047587cec3cf61d5b0f84829b411260a930fc187b942b8a17fc9370c32ec70421f089570c7db43d7a17bd064e4f3863eda3f610bd14d3863e0609e29270c324c3dc938e19eb087db251c3156905104c3863f260b8a9070c59742ff93f6193b08bd86193a090304f149d863eda17a30b2e85a8c46c30b1304f14f5863b7a39c096b0c7f74193935619ee0831ca4ac31e5d062e8310a52c31f2b0b954c586159a1d6d065d82aec2a560b2b0475820ec3c761f0905fa82744115a0a8c9230c7cac2d753861840085db4774216150f0a82454137e16bf1a504ee86100217250f6f85a3c2e9e16af068a858e42e8a152918d0c320418b217931750c7e4c18e536a1856682ab24d430bbb0f958ff0255431f2106404ca8616561e3a9150c7e0c1086085d0bfe4d286190217ed1c50c554c3aa61d4a9850c7c643b3120a18a958301a7e4328210495854ac3f561d3b0ab6875b4159a3d21841a8b486155a35218ec4876424a431d410b864e486106a0aac9490c30e43db1312185b48320242431771048f87efc3be136218fb685e8c3efa08fd0fc14c8862ee20bff058f829fc3be1342184568e902484308ad05b64e0862a5608ea9410c30043d421fa104a04ff062f462fc18b038278a6f83084313e0c224c13c53bc18fc982c2a578329c105b64cf0615261ee491e0c2ca417313dc18fc9879ca5b831f0b1ae0c7e4c3fe525c18f4a85ed273830abd064e4a7062ee220c10ef88551c2cee0aef048f8ab027583155306404ab06180217a30ab087a843f42298104a0858542e5629410bf748306180217a30ee387bdc10be1fbf0ab087a843f42298104a0858542e5608bf14a0c7cac115a0aeb0b038e9025c8317a304758301c74831f091520c21b413c532418bb887ffc2f4e09670ef84d1063b121f089220c7854132a20409420c54ac60830c0704f1481062ee2176d15c0877c42f7e1e7f0bf64ae062eda1e1f0f8f85fb27b03097516c0c5eb413c535818bb88227c12fe1df094c0c5dc413be09ef0ef84fa062ee21def0b1f877c24d031f6d05de85af4193932818bba85b524503089305364f20618021f6d067482ba412820c9d1840c2aac2d561fba9f80c20042ee20bff058f82d7c14fe33018640877c47a030a531680c594c3c6535018bb885ffc143e1dbf0ef84c4062f460bff0bff8f0042efe1f7f067f8587c177e1e9304f14f0062f460bff04c982e4c3bfe171f0b3f85bfc13c5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbd05e18b0d63b463435942082fea486b17250bb685d142c7215291d92887546f620bb30ff082cd43aa62ed50b0585fb4132a328092eac5ca4122a0cc094eac5ca4122a35b090eacd8242e493ed597d8832025dab08010b258752c3f261d530ff98554c6502159506404d35653ca09e2926ac54ac193538d58a928278a51ab17ff1272874dc4bca0b75057a827d4127e1ddf15f28ec94159e341514d287fcc10161f9306298592c1796174b138a88e543c5d3a559c7887c2254ab0801060085e8c2cca0a5904f18281c2c0e0b2b0f9582a6c2e5615d904a0829a42b8216190b9483202472b3295141085e8c1256172b0555854ac3e5616ab0bbd8581c3f76310104f187c0c5a293295941085cac15561f2b0b558581c3f762514944ac2bac2dd61f2b0b5582eec120e2514938ac5c94147209190b948e142462b15bb0603894525a2b38e10bc14d4563e56155a928ac5db43eda0ba30bd185bf417fa0c9d04f185d743fc617ed047187ca43c2a0ac30fce4d0562eda17930aa987e4c3aa61ff30ea58bf962baa09d50f0a826542fd92be58f5982ecc3f261d530bc98582c534925e598948c40453cb160718f2c7cac2e5628209f72c7f6419312ee58688876426dcb09150aea49b963cb21f6d0bd18b54475e22f609e72c2cc414412ce58b92828e4572124e5840085c942eda17ff169c88c943e8a09510464855c42fa61fd3061987e4c18a609530bc9855cc2c9617530fb9876cc14163b2505678a694754a33a50640857044e4a23990bf685d747d320b690f17858641106092915dc824fc71d21dde99d2c5db42e522bd90bf087ee42fda179d06604a696100217ff05ba82bd413ea093f1ef88777a754b08010bb68d294520a0c8115ec85fb2694b176d0ae089c94648a17ed0f94858642b721569065c49c96444a0c009d92c5c942c721529048c48c9610020c010bb685ffc43d22699156c82b3c6ef22bf913428570414023bc50bf68c914444b15bb05dd87eec2a561f2b0b5587eac15d60aab0f8482504199227c58b0887642778b08010b9285db417460bff0bff87ffc3e5209190b0c87e94194a09a50ab482f043f820c2104b885f4c3fa60833061987e4c18a6165304a9828cc2e66157305e585b4c3ee6170b062582a2c141635010f24832e418221db90f61876742f3a0ac30f6a8238c3e5a1dad0fba85ad2648b0c010fb685d7416d20c9d0b0c82ff412523d850a95824ac11d60c0704a087c246202161106648c4627b0b0c010b8d85dec3f060b651880823642c0e16110f9585cac12812685840085db43eda29050bf685d7457b20c8105298594c3c6635010fc487c2411d60aeb0b75854ac3e5616ab0bbd82eec120e0c9d188082ff43f0529058b9285ffc3e5209190b0c828e414d21e2f14028564c71c208430bbd854ac11d60c9b13fc4a0163b760bbb059587cac15360aeb13fcc7c24124a1fd895fcc30042e4a176d0bff899e466f217ed0f9488e64123215bb05dd828e42a561f2b0f1787eac15d608830f84824fc19921d911f94858443bbe09410bba857044fd137798bb885c9412962a591c6c4cde62ee2176d0b9582aac3e5616ab057587eec3e1223990fc485fb469e21df0933cc5ffc2eba3e9915ec878bc1106093f185c8570416d2161904948bee467321dde97dccaee46f731fbb0b5582aac7e512bb9860087db4193a268105fe8eae42c220941049585cac2a561f2b0bbd8581c62020c429d5cc92e418860b6518808236459730c070a9585c6a4973177b1c5cc54ac12563f28985cc200419020a530b29878cc6a021f890f8485bac2d56090715b44b4e6100217250bb685ffc111216c910f482b3c3c2226991c4c8dc644ab238d9156c88e642fda2bd9064085e4c14a61f930b2985f4c3c66350113ecc7d242c62097095ecc5c942e521d51048c858643f4a09a50eb4855c42fa61fd31f6cc7e4c18a615730fb9832e42b712ad98b9287acc3b6629e90fc98254c3aa231689c6cc20042e4a164b04a58752c3f2616530ea985f4c3c6615531a80832043e921d510ab849566100217710b9285db4140229e911cc8f1642fda094b152ccd8642ca61f4912e84f1663eda17ff0bae82da47d320c9d0b0c878bc17fa0929147485c6c2a560c0715b44ce662eea351891ccc5c943eda17ff054e87ca4193a09190581828e43c5d3e998b92828e412d21e18934cc20042ffe0b75057a827d4127e1ddf1a8c8cda456313899904c8c404613327190603482666e3238e1108c8210a6e3315bb138cc54ac76331fab0ec84ac664fd20c8104ca85e4c6b8209d49a8cc5c9441621ff319748282a62331f83108cc2bec2d56166b0ec84d8662c96094b0fc98594c2fa61e3304b8830c46a0134198b9487ca469413819841a876443f56152b0f6d82f6c3faa157493f4c20042eda3369064085e4c2aa61f930ea987fcc3a9625f094f4c20047952172490f4c5c942c7215291874824643d661db31974c7e4c12a60a3306198aca269d317450a948316271d3177510584a3a62b8a08d89874c5c942e8a16390a948bea26ed308010b908328419012b699a7085e8a66d317250ea8824542baa1ff3050587e4c12a631698519830cc6a022e698fa4855c26cd308010b92831cc14e61f93062985e4c14661fd31a8087d242ae209710ea8830c419012fa9840085c9412321eb304d9876cc3f260c5304a985e4c146615730fb9830cc190235010ea887d242b720c710518832e265530c011154c2b043b213ca98f59876cc3f2609530bc9828cc18663b289054c2fd43d193f2986008568418c209409394c56243b213b2986408aca66a023329861888ca63e9209709e94c7ee45a531fd3062987dca4a530c0104d082184128131298fc28b8a46612177a9714ca0846c53092b0b9582aac2a561f2b0b5582fec2c0e1fbb1fa8490a63ffe0ad30585830442d69202997e48215c75912fc98bd18e7245042092b0b95854ac3e560cbb0bbd875b46c422f089ce4c300410a20c510aab8db243f0a0b709b64c9e242f4526c992c487b927593) (ReplayFast.packedGroup 6 0x1f6d0bff8c30c2b5e31230ff68828c6f47096112948268412561d2b0b95854ac16561f2b0b0d824ec2ef60bfb050d82a6c3a360899125185e0c2fb2165d04ae85a8c163215230af44928e2f4638a385898bc8a5147095306194c28e2a621ef89051c2ea417fa3b229791c568c2d460bc30ee64ec8e3d222529049585cac2a561f2b0b8d85dec3a3620b50bac4c48e2e4a1f6d0bff8930c3a4209611294821843a6e092b0b9582aac3e0a152b0f9585aac2c361e5b0bbd82bac3f761ee5064e857142eba09030f8485e0c3f120959058c8f2042ade1e9512418785415aa1ff3050587e4c12a617930519830cc729a35009261c94a471871f6d041a8ce0a61871f6d041a8d50c4a52092b0555854ac2d56167b0bbd87eec728629829aa1c7b1457061ee49ca1c5ea42f862b830f72827147d063643860085e8c2c360bfb058c85a8c3c420961129485c4c2a461d2b0b9582cac3e561d6b0ef582bac1362213095c1cfa0c3cb53383849582aac2a5616ab0b3d85dec3f7629838bfe83274120617829f41c54ac5d07092b12944da0e3eda0bfb1e76854ac120615bb064e4f20e18b20859061c87c624907176d05ff85fb43e7a164b0fc98332a5e0717250bb687db4174617ff0ef48c7342ade1e25135e8a3f42a7a0b3d0e9e85fb43d0a1523197a89cd42c96094b0ea58568c168a1f2b0fc98594c3aa60bfb057585f4c18e61e330fe58554c2a5608e312e6824ac45fa33ed04e287b143fda1f09056787e242c7215fd1a808204418b21fe913368e3f245fb17250bff856bc2e0a264d1c7eca0843a6d28fd8bff8edf43c0a0c850b428b4342d421d369dbec7484100217250bb682e8c2ffe341511e68a6943fe6080b0fc98314c146617b30f398592c17960a7304718548c65ea273505a2827143d8a1f2b056782bac2c7215fd0f8487e246a020811062c87e6416521d290f8c85fb41902385104b48300c2e2208a504ec49af62ffe1e850a918fdb4767a16a112e6874dc2f2616cd0fc987a54157e1ff30b0a8a2343a7a3d109d9ec5c942eda1f6d05d185ffc55ba08850b82874dc2b5e16cd0f4a82afc2c2a0ad50ff98202c3f260c5305198592c17961dd30b858762c2e9608e30e968af74193a175d0bf682cf462392bdd8bff856ec1776152b0f958796c15d61ee504e287b143e120acf0fc4857f46a0208110b5a4ab762e4a0ba30bff88874479a2be51a0a87ae4534a1ff3040587e4c18a6164b05e58774c3b16174b04718f17471c215bb0edd82eec2a560b2b0f958796c15361d1b0f7287b14159e08990b1c8e4b278bb176d0bff8f2747b3a17ed15ce82b3c3d8a1ee50aad87cac2a761ffb12fa4ae762e4a16390594824627b3b1f6d0bff820d42eba3e99064e878bc2b761f030a958796c2cf6177b0f7285e0c3d8a17fc9e4ec5db43eda17ff041a876c42d9a1e95055f858543a5a311d0bf685d747d320c9d0f17856ec3e06152b1286859ec2ef620ec988ec20042ee21efd0661890443f3a170d05a08322419a1221d8bb685ffc2a7a0b3d0e9e85fb42c961f930be98cfb42b5e264d0e9b85b3455d92bed8b0a8a73267db1f6d137685a8c17f61ffb0a9587cac2b76155b064e87b9412061ec51e7649bb62ffe1fc31576c2afc65db16150f4a8a73279db08350bfd87fec16561f2b0f3d823ec41db17fd0bc14fdb62e4a176d0fb685ffc3fda0a9d0ede8c8b43a6e08850b50899b42b5e2d0d0e9e85fb42c96264d0fc985f4a4cdb17250bb685ffc2f8616a305fd87fec2a561f2b04758306c2a360c9b042d8556c3dca0b4504e287b143e120acf044c87e242c7231ad0bf6874f4725931ad840085c941746164b04a58752c3f2616530ea985f4c18e61e330fd987f2c2aa63501047182324102215fd04b8855c43f3208310f2887c642c0a0c81066c857043dd1392d8bff8af94682a1e19048c8a69414d21d290aec8e1443c5d322d8bff85b343d2a0abf0b0a8a7343a7a288d0ff987e4c2f2625cd11e685f0c2d462821151882fea479b17250bff856bc2e0a2d0c92e6c200415422aa094e6ccf442ed931cd8b9285db42ffe0d051b46854f4167a1d3d0bf68592c12961d4b0fc98594c3aa617d30ff9878cc2aa6334d0e9b889342d9a1e951fc64cd362ee217250b508e5343be20a3111944e536100217250464825c42ae21e310f28832024c9b17251bbc8232412a215709126c7e145b1a330917c64d1363eda1f6b199a85aac2cba08070ed14fe3648a23d1097c6c7db42f46177b05fd8568c3b460b130b2e85e0a5b1b28211ac6c7db412560aab0a9585aac17f61fbb179a4ba363bea164c9b46c5ffc721a1d370e908fc32651b17190b6c48a3615d628950f9582eec7269248d8a95856ec71c1288d8bff85b3448a223509f86c5ffc57ca3ef514fa82b3c3c5e15250fc2894345a1b17ff146a856ba4a1b1ec513644e4363eda17ff0ed885a8457ca3ef505678c7d43b0a1ec514fa878bc2a4a1f030f728796c2ab61d5b0a9587cac195615bb0a9d87fec19f638e10bc182ff4636a0c9d0491897d62d461fc30ee64a7d6746a172498fac5ffc49ca15ae9f7ac5c942c7209190f0c82ca43a522870997ac7b946a2a27349e7ac7b043ab12cf58588874c4796924f58588874c4144128f58f8682a8a61eb172505d185f4c3d660c2b0f0c858643f4a086506528269418e217e304dc8238c4e1208f898bacd054190121758bd18b1d42a560cbb0eb685c4c10da3275939a87c2478eb1f2b05754b1d63eda15bb06838b904193a0903049185a4a7f6b17a30e9282a4c3e123d090eb64aed618022e410b108d4c27b6b1e5b05ad854ac2d562e4104dd875b2636b1f6d0ec287b943cb6155b0a9587cac2b7632b5939a8248c19393cb5840085e4c3ea60c810aca8a382516b165305294c2d617860c9c905ac5e0c3e060c98979ac3274124615a2939ac2eec3ff638e10ad14ccd62ed61f6b0f9585aac11f608071c9ac5e8c71c215a3058985e0a7c6b1f2b17e04b8d62a563635982085e8a4c6b0bfb0ed14e8d6147216690f0c4c8d62f46))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x156b0af58a56c16920a8104d84dcee3eda08350af58236c3db60bdb15858842a5a770c010b9282ffc5db6083904b28ca442a721e3904428273c2a5e348b0bb78ed2c3d7e0ccd134d875b46a620baf065d85aec2c4217451d92854a42a561f2b0f59826cc66161ffb0fc98314c3b4615730fb98230c7db70cb90edc4bb6e2e4a1f6d05ff820d450b6176f05828cd6c124a1d250a978d22c109e25290e9585cac16561f2b0bed82dec2bb6328a99adc30046cb60ccd1728876441582299b14adc3004125615eb04a0858841691365b8600875b46a620cbb0f5d8588478b7152b0655824ac14d6385b91548250250b70c010b128f66c199a1d6d065d87aec2a560cab1f4d829ac45513d9b86008b9443b220ac11f4d8a66e2a560cbb1b4d855b27d37092b0af58e12a6d370835174449a6e199a1fc30eb6832ec2d76152b0f9589c2c49371ffb0ed14e26e2ee2172505ff87ffc2eea341519158ca4442a61ff304058282c3f260c5304a9828cc2d160b8b0599830cc3be2367304648d1ac3c0a1ea50f828764c50361f67042782ebc5fd6176e940dcf3ac3d2a2d6b0efa88faa5fd7162504d0894a410c2092b18c589c6247d717a31d75894a43f1e098f06668b62c2d5a086d04268278c184628b30b034ebae1256152b0bbd8d8846c513ceb840087ffc2ece3d730f4a8f9ac2d5a2d6b0efa8799c189a0ccd0fd8824c416da0c810a9688bca5ad7080105968554414e21689049885f8419013e6b840087ffc3ada156d16c58e9cc2a5a1e67064082d4445e5346b8400855c43ca2286b98c88320260d71f850f9b481ae17fe1fff1dd587d9c11ea16669dd5c2ffc2bea0cf5059f48eae17fe1fff0f53857d4109d25ab85ff87ffc14fe15f504b3486ae46e61faa9f55c2ffc3ffe16a11a0a8e0cc3fe60a0b0b0587e4c12a61d530f6987c2c2c9609cb061982ecc55662e33044885ed410ea09950f0148cae2f0a1e8e9e95c5dc42e4a1793052987e4c2ca617d30f19877c4119209510b38498ae2f0a1f850f6b4a8ae3f0a16369915c5dd45fe5222b841a87b6c17b61fd51825490ae3ffe17850f534a0ae122a1fe10ea8832a43ce237cb866089f2e49621fd29de5c2e542ed20a210f7c8a24c19a52dcb865d8892c3d7525cb8bb685e4c2aa61f930ea987acc3a963e991365cae742fd93acb84ba8a5443ae932cb840085db42f26164b1c38832024997083505038781c16560cab066d85f6c3bb61e5519a84ed2e2c2a2d4b19a5c2d443fc21d2917184b52e70a2338a9aa5c20044b9a0c81048a87b5262970b4904ba832c43ca92e4b8fb68210c3f06085d1da94a92e3ce228a30ed94892e2a560cab0add8301c19f622309c25c3004561609409825c220c3ae9204b8b2c85f627f1708010fff832041922085306298274a671708010bb68c0c44b152d8b86668d62e7ae61d6c92c5cd3447d322b9d1a504c62e1802083504a0824ac2a561dab0f2d890cc1a21328b8fea875d412ea083d05414d22e2d42248b94fa8e22e3d661db30fc98254c2f260a3306198cd324e1715eb19858ac2e2d620b489985c7db4106a08db0f6d82f6c3faa1d7504ba877743ca9210b8fea825d43aea083d0f2a4982e2a561e5a9d05c7ab41a252a0b8ae687cda64171fc30f464882e2a563c0b8af58301c46a5340b9c9a87dec19f60b2b065582cec3d762d5297f9c20042ee217250b5082214682a38330ff98202c1416160b0fc98314c12a61d530519832cc2e160c3305d98e6cc3be132f38aa8855c245e717e10b444f3ce3eda0b6b0fb5854ac2d5615bb04038327417861da297b9c214c3ca60c5304a985e2c13162e8c91b9c54ac5c813d73865d85aec3d7625738a9587cac195615bb060387fec19f63f509b39c5c94160a394c9d39c7ffc199a1e6704988554414e12c738601825a42db20a190e9485c6260e7176d0f3485c4414320ad904ec85c6418060b290bf648ece100217710b928aacc2bae39b38464825c42ae21e5104a882a2419120c810fe0882ca556708010b9285db459ca3e99051c8b0cc190138b3924687eaa51671f2b139a4c2ce12620c809059c5c942eda1e190b0c858e42b521e1505ce85ad246671fab0635859ac2a561f2b0b55856ec180e1ffb057d8fd425c6708010b92856542f6a0bc10ee08786478671fa504b84b0ce12323433845485fb248671ec50f724e0ce41622c929419cd0542baa091518e94ff4e2c1638510ea982a8417661e1895e9c7db42f460b130fee85a0a5ba708010500874a4592636d1048c4c74e100238511058832025da708010b258752c3f261d530ff98554c190220b10aca8d94c3dad38d3974985fb251a717a304f18b9042d253f5384f18bd4e10da15230b4949d4e2fc608e29da9c20d42ff92b538bc98320266a73c5111a9c5e8c54820b4896a9c2ab412d9355385ff85ffc14fa1f7e94a9c57143ab131539e4987db242a737691f988b24a5ca73c830b924d94e6ed209d49329c5e8c145a162d0ab64c94e17fe15f50f7a87f7a58a709950601896c419a938538536825b250a70bff0bff85dfc55c21f7e97c9c33d42ae93793864e89e4e7c6a0bba9dc9c5e8c3e2609e299c9cfa4c2f4523938b9285e8c17fe1f05058282ebc2ede319384e28864e3dca3e938f128278a5d27164b0ea587e4c3aa61ff30aa98b24a45270b2b05034f24e2b7a0c9c9649c2004190237691b724e24e3c221f589449c254c2de530938bd185ffc58c617851909856bc14fa354304b0894a4125638c30a9585ea43cb6093b0bbd82fec3dca09c51c5187db42f06165d1b214c84e3d720a7d0b9285ffc50261f0504b0874da50271f6d0bff8ad8c41461d2104b0894a43a6e092b0e9585cac11560aab0a9582cac3e560cab0b558796c18b60b0705758766c3f761ee5055c832742b8a0903049187c242d2615490602855bc3d2a3d6304ea89d8e1866095305054ad8e3eda24c30ff68de8a7ac708010bb885c94682a394d19b4832042b2a1e3104ea825c43fe61f491531c7e4c746132638aee87fcc3f261f4a9631c54f42f0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb10f748281259df0c010f1085884140938ef8600820d411062e6f0a95826ac3f56167b0bbd8f1bc3b221f830f8482b042ffa1e59067587d8416561e211f37c2a6c17b12e6f8600820d411b61edb05ed87f5440f62f929e37c20d43f56167b0bbd876443f061e110bfe481be2eea34151c1987fcc1416160b0fc98254c3aa60a330b25830cc1766334d1559823bc144a0b2e9f57c88bc3e12272f0f9f85dd4682a31cf1c198216c2c16152b0ea98796c17661ee504e2857143f5e3b250ee749cbe180208351d17854ac2ad60c9b042d8236c3db60bdb0fea8cf3c425f0c01044187f645f2615210f2a4e8be3f561e5b1917c9ca43dc9222f8600823ac19d6152b05958796c2cf6177b0eb582a6c18b61ee518e787cfc4b9e33cf85978d22c11de0c050b1087ac24b9f08830fc18812c5c9531cf8b9285dd4682a322b1c1987d243fe60a0b0fc98254c14660c3304b88cd3410620c0504774c33e74ae3ff69067c5e8c2b9a1d6d065d82aec2d761ebb0a9582cac3e560cab0add875ec180e1e7b0ffd89cd419f638e10ed18c93c17063cd115e94c93e3eda083510704f13e100217710bba8d0543d2a2f310ff98202c2c161f9306298754c146617b30f398592c14e60bb30ef88c1cc10220c81048a8b1cc3a5229cd04fe8b94a4d1f177105ff87ffc5c1e17670fb38e3dc3f5a15490ea48599c2eea34150f4a827543fe6080b0fc98314c146617530ef88ebac7c1e1ea70ae68f5cc16da3ab112bb4f83e59ee0c009707c20d4504224770495875242a561d3b065d8da42581f0bff0fff8c404172616070fb38c7943e6d3ff79adb8e7dc3a923df71410824ac2a560cbb1f904f7de17fe1fff0bb38e3dc3ecd39f7860082ffc3ffe24770bb387d9c2cce17751a0a8e3dc75d624f70f538b3de3b420a6104a0493de3bd228f69c7bc57346b1528f78bb8855245e621ff30405857347ae61f93062982db4146617530ef888dcc4aef0801060087ffc106a09ab05b5874ec16e216510b6085d84155a15c10ee88320453aa1da6923bc2ffc5042092b0e9585cac2a560b2b0f9585dec68621deb0b038552446a636210b7f4d6de1802177105ff87ffc106a17370f9b8329c2c6e17751a0a8ebac4a521ed71c1b8bcc43fe6080b05058582c3f260c5304a98754c1466164b065985c2c18660bb30ef888ecc66b6086d0aa48f02c2a561dab0fd58e8dc6c6f1d91056083442746f0c010fd58796c3b221ee505608a9543d8a1dd69c1bc24942c4a15d71f2b82f5a7faf1fff0f0285d9411ca2a2b0bba8d0543f0a1737065382ffc60d6262b040085dc43f0a1d850eeb8bcc43fe6080b0b0587e4c18a61d5305198592c179617530ba582ecc3be23b2504eb8cd5c2b820c810fa88a75266af0c01148b854ac125615bb118a8250471c20c430560884627caf1725051c859a47fa628329d2bc2ffc3ffe1db11c4d8a99c4f4e1e050bb28799477ce1d3f0b3382cfc552e3b9711b98a45a772f15c104d087a3c6b2e0be110d5876426b2f39970f42859ba732f08010a98876143d5e3d2b0640875444baa27cb0f384aa5e1802231704d0878842c421e8f05a4877ac2fd60b2b06558281c3d361e850b378922c145e2b690fec48c5e522e152b0ab5857ac16921e8504d84a45e1802083504d5876ac3f56171b052d85dec3b220ac10688825043ec2172b055583464130a1f2b0b558210c188616070fdd89b9277cf0bff0fd68f79c6df616fe9ef3c30045ace34e7137382b046ece09ab0fd58764411c236e78ef4890aa4dcf33bb11bd854ac1356177b0fb08346465a134e7860082ffc3ffe1f6719b382b043b221fab1bb3c54ac2ad615eb1b9d8f41a66cf237b1d338f59e2a5609aa96b3c3004106a1621049082d243bd617eb0595832ac13b61fdb19a84e99e2f0a1f609533c300417fe1fff05728c40417260c070b7f87d9c167e152b0fd687eac455233ba93d3c7ffc657622270fd6821b42a921d490e9f8599c3e722aa71294874ac2e560b2b0f95877ac2c0e23529553c3004414e3c0b1e53c54ac13561fab115487d82714f0c010f2d8f16c3ab520a7860082a043c42372791b989c9e3eda17a3041a876ac3f561e5b0bbd876443dca0d110aac8296418861f8304f187774140e0b2b054d82dec68a12227860085c943ffe23c704b28ca443e7209390b9c822142ece16670ad38d22c174e32c71b9d48f1e5a0e36fb12e34b71e3c7a1e549ae3c2ae43ff125c78fff8c71c66b6166698e3c30042e4a1fff15238831c3d4e08851a638cb1e2a5609ab047082a0419c134c78fff8dcec44560ba712458569a418f0c0115a38e2ec180217a3041a8d51a568f0c010bd1820d46e76152b1aa3c76ac3f561e5b0bbd876443dca0ac106888556467763a479e6887e0a548f2dcb0ab68811c4a5208611d5d824ac708f33bb0a9585dec65a12047860087db42f463287054087b045e0e373b0a958586c2ef63e87058c8210c187a170310c3c932c13c53e878f5e8ab843b763f7b05958336c3ca9328786008a56c2a5609ab0bbd82d847df609210b818fdec55c208429783c300415022d8b1b4d854ac2ad615eb1e83c26c416912d078b9287ffc124a1d250b128dbec5df6166705d38569c160a348b0f538d8d42a560c01041a8586c2ef63efb054087b047bf61dbb05dd82cac3e560cdb0bed8576c47f71fd51d654f7ee55c232d1042182c64140e0d0305958286c2bd13efb95dd85e8a5df724fb137d4dbee72f61d3e937dc5e8c74f6166f05178d22c3d1e25291f1a85caa49f717250582822142e1e20fb9d75894a27ef708350edd82eec16561f2b0bed8576c66a1237b8600820d412561edb05ed8baea72f71f6d0bd1823f419fa36210eba85dec2a560bda9d3dc3004106a3fbb0a958236c3db60bdb0fea8e1ee3aea09750681881ee12421e549fddc30042f461fab0ec882b04577709e319ddc3004106a0a070b038781c16561f2b065585f6c2e561ddb175dc25043faa092104ba4eaee4a52308115704caee17fe1fff0b7f87d9c167e1fad169d4e2ee2a56) (ReplayFast.packedGroup 6 0x1fad0bd687c24138a1ee505e290844e4221f83042185bf471c208a30fcc856ec2b4a152b0ab882e6c2ca21d78b908c7ff411061ed90523508465c6a177abe08c75b416da1fad0bd68ff043e121f2b04c4827142b361f9b139a87b942cf215f90b5c50046199a4720bff0c5db43b2a51e10f6a87fcc2c161f930ea987c2c17661e191d928fa643ad216dd0b238291c3c8e1d8505128f77c48fe1ee504e287c2466b616ad0fd6829d42d8d51e18bb685854138e0ccd3670827543fe6160b0fc98754c2d160b8b05d9877d43c323b250f6e8591c109a1d850b568b62ad9c31775049a85b1cb1c23b250b23876148e4158e18b92826cc3b660c5304a98774c14e60c330fcc856942e8a77618b68855c2aec309fd05948ae7459a21798adb0cfcfc2d0d6b61bcc09b304e8c25ea1048a82a843fc21d290f6a824643d6609b30fc98314c3c1617530b858312c2e960cc10bb885db4174646610be6830b4156a09fd3330c76542fd946618bea85dc42eda0ba30bff87654a48217ed04fe87e74156a0a890ef187cb2e8c308010bb885c941746164b0f258252cdf021f9306298594c3e4217d30f59831cc3e661e330fd987f2c3c322ce5061087f0417821f190f6a827542c2a09350a9a87e642b4a1f25066282b1412e252c128d0877c411c615ad0f245468617fe1fff0f7b8217cb3015ea18bb882e8c17fe1fff369082f343f9a082d0fcb87bdc183e085f0fdf829fc12ce163f1f9f824dc2d426b2138505528619761ebb0a95832ac2b760c07067d97302e1435ac10b0a822fcb6421f930f598ec947dea09af04b7832148e4371810fd68b62ab643532104005ac86199a08bf0b0a96b02a643179305c590c8619027d21849882e5418996d21a890874842eda15d504ea878542fda32cb04ee87e4c3d661e18a890c7484bc41612198b8830643d862870af10c20042ee2176d37a096b043c2a16150f1a824d42a6a1d550bf6997043d6609b30fc98314c2f261f53051985ecc2d160b8b0fa582f2c3ba60b3305398772c14560c810efa82da48f821df10598828842c920c4ca3e0c5c9417460cc5062c87e642a521f1905688770c2d120c650bf18238c144608030aee59706100217710bb6878647dea0b690f6e832045ee608530f298314c12a60bd30bc58262c11621df5052482132b583176d0f6a8c0c43b2a26caa960c5734199a1e36a160ccca42e497cc1841a8bb92b98338e119685b3061002176d0ff98582c3f261d530bc98592c176625cd12df5c3063c321fc12060583067e3e1df0a060c25c4fe831f493ea057d062da22e68b7a0c20042ee217252ea087acc3b661f9304a985e4c14660c3306408fc7c63227d418464877c2ba8308010bb885c942eda2b9d0f0c85fb416d21d950f6e8fa6419021ed50bc98294c2c2a09350a9a87e4c2ca62f730639878cc3f6616310f8c877c4e4830cc50fcc549062eda0aa10ff0874a43daa09190eca87acc136617ed0fc98314c13fa1e0b0ba985c2c2e961f9d0bea833043c1a0ab4b7c0c20042c961d4b0fc98754c3d66155312e6832043a520918b9c0c20042eda16a10aea827543c2a32cb0fc987acc3c3209dd06108e34af3031d211fdf5660614fe09671164824dae3033d731eef9860616da4181845687c22fd0308010bb885c942eda0bff0bff87ffc5ffe4d0105a7826dc188e0acf04d38273c3b9e1f4f0ee487ce4172617751a0a8fafc3fe60a0b0b0587e4c12a61d53051982acc3e16164b061982ecc556620bf19a68c8ac3e9209710ab8830c414920849064085d042c3208e904ee9b4062dba0c74a680c5c9417fe17ff0fff858e47f7e1ec70acb87ddc2b3e1f3f0f1f82fbc127e1d3f0b3382cfc3b921f3905c98a7fc2aca377f103f8f5cc7bbe1f0905c48271416da1eaf06668ec94147e161519a58c0c288030c01047582bac2a561f2b0fd585cac70b560018ff0874a46f62091897ffc5c942ffe23ff0b1c8fefc40d6093e91ffc2ffc2ffe1fff05678269c2bea09ce94ffc87fc188e36be90ffc5c9417fe17ff0fff858e47f7e1ec70fbb8567c3e7e1e3f05f7824fc3a7e1667059f881fc60fe217f0b374ddfe3f120bf118674edfe18020cbb0f5d854ac1956092b0475829ac12821f0905088764242ff1e851eb9891fc3dca0a250b1287894145e347f06668ed2c147d347f9f1f875b248ff1e5b0aad895cc3ab5307f9c458fbd240ff3f3f0b1b4fefe1002176d0bba8d0547d7e1ff30b0587e4c3aa6164b05d9896fe573a1e19048c85fb43a5231209f5fc200471d238b09b5fc2ffc2ffe1fff05a7826dc159e09a704e78773c3e9e17751a0a8bcfc417f09d71f9fc573445912f3f99158e0cc1416095306198fc7a667f21d504fe890d27a7f152b042d4b4fe119229909a9fc796c3dc9253f9b108b92a727f1f830eee8310a627f16c10bc4484fe3c221d909f1fc5e8c14da09e31149822ea747f17a30bbd833ec2a560cab0f9d8756c7521243f86668208a707f17a30bd68af7c13c60c070483854ac2d563a2f12c84af7e2cca36df11efc7c247bbf08eb057585bac2a561f2b0b5585dec17f60bbb04838fd426dbf08891b1a854ac13561fab05cd859ec2ef60c010fb6820d43b220ac10f44878443ec215c104908cd7c110622a099afc7db42f46083504f18281c2c0e1e07059587cac195617db05dd8776c3faa1575068183274153a305f1c708310c2dfa165d04ae8fa7a60bf08010b9285db42bae09d7051c8972c19021d29048c87acc17661f930ea98592c2c1617ed0eca8d52a7d3f1d791d4f8593c43aa0bce9d4fc5dc45e3e3f1f0ef88f27e3c6628b51a4fc28cc3c661f930b2987acc12962ab29f8fc9f642e492f1f8be9830cc3f2609530bc98592c3b662ab29e8fc76443d121d789a8fc5c943eda17a30ea182d0c2e861f430571820742c3a0cb71f57881bc3e7e38ef05978d22c147208ef137782cac19d61f5b0f1d87c247bde152b0ab58306c10b632ee9ef7c20d43f5632a9064a876443d121d890f08826343b9e3b4b0adf49bbe3ad60a1b062d8cbbe59de)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x393f0fb6579a618022ae10f6082c62ecd309110bc4559a65a7e1724b334c7db43fd60b9b0b3c879e43aba1fa8b934c5dc4e0d25c693060509a63dca09c50f84571a61002176d0519878cc3f2616530f598294c12961e1915ce9a322e0d308010bb885c9410220cc50464825c42ae20951054485544e55253a90f5987e4c2f2630b2b9d4c2cac2f3553a9840085db417461e191f7a87f041902179304298294c3ca625cb0fc98314c2ca60953063985acc2f161fb30fe58262c11d21f190efa87e543dba1f990426857f43d5a08e2b954c7ffc2dbe15970b3387abcc9523ef50b3783214a9533aeb1f94592a617fe17ff0fff87acc136615b30fc98314c2ca61e0b05f985c2c151617d50fba832d413fa46c8a394c20042ee2172505ff85ffc3ffe1eb523149ef243d6609b30ad987e4c18a616530bc9828cc3c160a7305f985c2c15160c810bea87dd485821df10408833148d9209fd0594831628c53172505ff85ffc3ffe1fe10e94824643d6609b30ad987e4c18a6165305198782c2e160c4b054585f543eea2d3f040085dc42e4a17ff0ef887d242ae21f4105a8822d43e6a15fd0f965ef26100217710b9285db43c322b9d22e48320416d21fc1216085fb412e2094b04648d7428b93177105ff85ffc3ffe1793052987e4c2ca61df305858322c3c66090b0fba85f54c18246c98bb885c94102208c90ab882a242aa217150f9a50b263b0a1e850b97573261002176d0be9830cc3f2609530bc98592c3b6625beb464cc4842fd948c98fff8215c2ace15df13299fd2671720cbaafa4c5554d6927d490bcb85bdc103e1f9f043f855fcd6c16b4984228345c14ee16ef0a8f8327cd6c17d49840085dc42eda5b310f5a9b1243e02088105c885e443f2216570f2b85d5c3ce217d3061987e4c12a6164b0ed98282c3c323b2515ce8285c2fda1d6904ee8785c3daa0c850b0a900443b2d6c49840085dc42e4a176d2e84857943bca0be505f68325c19de179f0f2f8257c3ebe090104f687b543fe6080b06058282c2c161f9306298594c12a61d53051982acc3ce609cb05e5829cc2e1615f3061982ecc3c3209191d92832bc9d1216990f4c82ad47e3e1df1046498b429d1317710b9282ffcd9126b090408826643be21f492044825c42c060849051883124b6116c898bb885c94174615fd0acc8238c81121df10464855c42aa21d9f0ec290042811317710b9282e8c3e920c2504b88299414620849060996c263db208e8b584c5dc42e4a1f990ad28331412e216310ef857426100217710bb6951c4f41217c90414831dc15ee09190f59826cc3b661f9306298254c14660a730619983042e4a0811066287662f41317710bb682e8cb2e27809240487f843a52091904d98314c14e617990ecc855f4188a6b60bc04c2e8c3ec617bf35b0520261002177105d1987c4188a1e1f067885bc4d98273813af887b543c2a1615049a854d4fae258e10fc9878642f260a330b258320416d22040baf8d17c43c322b9d30b8517c63d6609b30fc98314c65960a7304fe88f02c3e308010bb682e8cd6c2097d0abe8255c19da62f130b8878643d661f930bc9828ccf9620c80b178c2004fae21f930bc9828cc19026f7106198254c3b660a0b0f0c8ec943daa15690ed7858543ade0c85200885afadee308010bb885c9485821df104088331411921f9904b8829cc3f820c5304d987862fae315d30be9831cc3fe609d50f6a854d42c2a67d10fcc565c62ee2176d05d1879142efa6b60b0b8c20042ee217250bb682e8c13ba0c2137c0832042fda2b810bc98294c2afa177d0fc98594c2fa60c730f198fc7c3be208113920551c6100217710bb682e8c3bda164304a18558c3ac608d704ff9a2c4bb621f930be987acc3fe6158b1d9285ebc3b0a401104df85854121a0b2d1a689f6c67e3e3300aed8c20042f260a3306409f2c4ed621e191672829a42ad21d2f0fb78220c144a1fd9064d854acdd63167b0bbd8b92aed631db305d98254c3aa60c330b058cd343daa1f6f0b0a87a148563401104df5f2c6100217710b928208418421e190ed98254c186642c123185a2c6122a1d2919a582464137e1eb30ed987e4c12a617930519830cc669a1f6f0f4290042b663176d05d1968c42bda1ded0ab18758c2eae173f0bba914c451622dd33298cbec43fe54531840085dc42e4a1e9504ea87fcc1416160b0fc98254c3aa617930519830cc176670c10640518c63be208c904b8568c61002176d3a289374497a21eb304d9876cc17661f9306298254c3aa617930ee9829cc1866160b35e885dd47d7e15d5145885f241052161533e882e64166a1d98b3e8c5c942b4a174506629dd82d7a31777372852f461002176d0f0c82464764a2b9d0fe4874a4a9a14dd1840085dc42e4a176d0af28779417ca0cef0bcf8267c3daa17750ff98202c14161f9306298254c14661f0b0b85830cc85a21df10408823243e6a62d18544855c285a317710b9287d2412e20849052485ed2a9a308010b9285db417466e510bba8fefc5da6157d0ebe82df42efa0b630fd19a54418420c810bc98294c3f2616530ae985f4c18e61ff30425878cc2baa16152aa882044be822440aaa8c5c942ffe56510fcc833143e5969518400827543fe61f930bc987c2c19020bc10fda5b9463bde153f0b1f93402aca308010bb682e8c13ba0c2106409be042f2617ed0fc9855f416fa153f058585dd419697451840085dc42eda1f01044085e443f22165704cb879c42eea17d3061987e4c12a6164b0ed98282c3c322b9d04ea827742fd96b91840085dc42eda0bff0fff9ad842dc21ee104f0857842be21f0706438561c128e17470ae38309c3c4e1601047896d842d4257613ff085fb42c961e4b0fc98314c2fa61eb3063987fcc1616158b0ae5825cc12323b2504948591c3b0a3ddf123f8f5ccfe22161504e38333480226ce10b63902463d2a09d4bf88c5c94106a1ed511a885a542d8e401104e39f0448a22156d0a9682ad42dfa15fd0ae1824343f1a097105529c8443f0627510bbd514462e4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba3317c9ca1411da099d0b4e856743d3a56c504b8879c418ca15a5398c85d44101a0a330b19878cc126615330fc98314c2ca609530ea982c2c1916158b061585e2c14a60d0b04159e614f28a17e3047187ab43c9a1623216455b16100217710b9282e8c2fa61fd30419830cc3f260c530b298254c2f261ed3051985ccc15661573067985fcc3c161f0b05c582f2c2c5617530b6987dcc13e6170b0ec5828ac2be60a8b0ed982b2ce6321df1374297e142f1a49450b8682d44190279450588879243e4a16a5061289d4af28b0bff0bff87ffcfd094945840085c9417460bff0bff87ffc3a5a080d04718309410261623050987924117a0cb90bdc9511414020bc10588820643eea17d50b1c8304411695445840085c943ffe0c81066087f843a6a16350b6282ed414ca0a39054857e161002172505d182ffc3c9a79850e968203411c60c250f2485f0414aa1f110ada8344c3b4a08650fdc822f411720819057c823a2f30b080105ff85ffc3ffe170d05a88320410aa7e858fba85f542e696e8585d182ffc2ffe1fff04d6856b43eea17d50471874b42e6972858bb885db417460bff0bff87ffc860a1ff50b06830343ce217d30fe9820cc3f260c530b29828cc3c160b8b0b2582f2c2e160a8b0ef885fb411ba0cdd0f26826b42b5a1f750bea8238c2bc61734a182c20042e4a176d05d182ffc2ffe1fff21fc825c43ce23f1f063282a942b4a1fa5398c85d4416a2080d0506828cc2c661e330499854cc3f260c530b298254c3aa608b30f5982c2c19160ccb06158234c13a609730bc58294c12960d0b0415832042fda0c55046e87d7415ba1e4d0510832f4103215a931fc8238c3d5a1f750bea85a442e6a1e990b6c58fe62bfa17e2a1fcc20042ee2176d05d185f4c3fa61f93062985e4c3ea60a3305c58592c17961d8b0ef885fb411ba0add066e879342c9215ad05108238c19021d2d05a8834542e1972f98f7285684714d62f9840085dc42eda0ba3263c82374c6f217d30fe987e4c18a61793051985ccc1716164b05e58762ce6321df10bf6826743d3a090d288c874b4190208e30f098584c3c9217c1062658de6100217250bb682e8c17fe09710f3887e94e6320b510519858cc3c6615330fc98314c2ca61d530f598562c1996178b05298252c10560c810bf6826742b3a1e9d0486874b411c616130626822f418420818a63cc20042e4a176d05ff90ee412e21e710fd29cc6416a20a330b19878cc3f260c530b2987acc1996178b05298252c2c9a0c81066e830842fda159d040c822f2877317710bb682e8c2fa61fd30fc98314c14660b8b0b2582f2c3b161df10b268293419ba15ad0bf68238c133a1e9d0e9682432ad73176d05d182ffc2ffe1fff0ef68290c2c861e4304a18550c2ac61d630a9382c9c11ae160f064f8337c2afe09ff057687bb414c615ff047f8239c17261dc90f9c857d4cc72083f3b1c938e49a717b39840085dc4126216310ef8828cc3c661f930b2985f4c14a66168a69cc200417fe6a190b9e8313c19960acb0fc98254c2f260a330619952a4feb25e39845082c8419014e39b91c85c92ec7308b704e6880a2cc736a39045b9e8e63f0a5a399d758a082d4731725311c9c8e6110a6a190627588e6eeb21775046a82d542eaa173f22ec85f4c3fa60c330fc98314c12a61793051982e2c3b160acb23ec82ffc3b0a1e850f9e85ebc9cb21f6ea3ecc20042ee240111d758f5cc137e63190586832042aa21df10618859329bb325290b9587caccbb31607196851766a5b269d9288c90ac2d3b308010bff91b642c661e3306298594c2f160a4b05298320485820bad3e9051b662ee273190ab890044137e1551306054b6610020bff3fac828cc2c661e330fc98314c2ca60ccb05798294c3e7a1e850ec287dbc2f5e425928ac83202feb31e850ec287dbc8ab217aebbacc2004d4320c4f0b50971643d0a1d850fb785ebc9cb2515922ac858cc3c660c530b2982bcc14a642590640515662ee273190ab8825c412a20a310ef8545662e521d510bdc855c42ee66e5997689cc629cb308010be987f4c3f260c530bc9833cc3ee64259064085ca43aa217b8a12cc78c42ad216f8ae2ccebac7ae663193dcc85cfcf5326a99040085c9481320c810aca8c6442b4a73190519858cc3f260c530bb985e2c17720bb10b265ee66100217250bff87ad4802209bf0b0a9066493321f49398c858cc3c660c530b2985e2c14960a5305d690c82933308010bb8855c42aa24a18a0ccc20042fa60c330fc98254c2f260a0b064082e5415a97a998b9f90a64d53317d30fc985e4c146673193a0c50a6610021725204c832042b2a319104649cc6414661f930ae987fcc15aa16150b68824c43ce140998bb88294c2ca61e33398c855c47e3e1df10aa8826fc5b1616ad0f4a8c242e63317713fa085c92c6330c010aa0824541282511904df900445b160ccd05b69c6043c4208ad0ea4821b46e4d511985a882c343b160c530fe9959a42ee2172505a8855c4161a1f4915318562ad4331785107d5286663227db0b90cc20042f260a3306409f0662ee242c10ab8825443be174198400832042b2a3191049885f4c61c2164ca40cc58c42ce170198f4a854c4189a09ad1e955ffa673a2156caff4c20042ee21725040887f841902179304298294c3f260c530b2985f4c11161e330ef887d2412e20a490424821d2abd30c81048a9eba28bd30c433cf4cfa0c2ef559e985ff87ffc110e15f50493547a618021f6d0614828a416315ee984f185e8addd31725042c826942f3156e9857599ba63e56172b12945eba63d2a0ad4ad74c20042ee217250ff98282c3f2609530bc9828cc18660c810ef885d045cd164e98f288df2cacd178e9840085dc42e4a176d0ba085aa42fda164b04a587e4c2ca617d30f19959a42ae21f490ef85eda62e4a16392fa45ada62ee217250fff8274c3fa60c910fa48212412e16d698f2487e4c2e65756986298792aaad317250b258252c3f2616530be9878cc2ae21f491920585a62ae2416985a883202fcd3) (ReplayFast.packedGroup 6 0x91915ec85f84194a09a50bf6877c43c921fb90ad682b0c11c5740d85ca93cd2a81b38e10add82eec2a561f2b0fd582baccac9700daa5096bd42ada1d6d2cfa88ccc7bbe43b4a7fac7db42f46177b0fbd823ec2a560b2b0f958266c11b6363533aa85e6c3df61ffb0f1287c4c3caa16b90b5187fb42cf20822acfac30043cca0ca30f91907d4150273b4a0fad5bd42ef6152b06838d8d42e061692ab7ac5e8c1086170306818861ab5eb0c010bd694bd4794e3634a97ac5e8c2b827275200888ccc48fe3ddf1c1f8263c3b221f090b0a9575417c215890444878443d121ee504878d8d48422152b05cd859ec17f65b753dbac9e4c71c15b758b9285db410860c4304418340c2dfa324f068785a8c18727a7505bc857e43cf20b0f0ba885d14de4a0cb9333a87b543b2a17ed0554856e418b208f30b29859cacceb080b2d748ab42f4eb0b2505918596c3e561dfab93ac20043b0a1e852bda9bed4161e170f0a98981d41902282b04879e1d6f6aa76a50bbd876442a561e111618581d62f263d2b3fdac7e4c2fa63f1eb7dacd8d4cf6a77b58a9585deaaf6b26a11c7059ed6f6aa08433db48220c3c9e248b0b275ced63ada0ca331dace11c46f543b59a2087642fb6b1f8905f88e95adb6b163935c8536d617fe17ff0fff87dfc3e721d66bcdac2ffc3ffe171f0f9c87e9ae36b0bff0fff8303c3e7216a6bf5ac2ffc3ffe08870f9c8249aed6b7b690f6755ad6e7521678b35adcc6469e24934bd5ac20042e4a08210610825c43f4a7319135887862f96b164b04a58752c3f2616530ea985f4c3c6615532c5adcc64d16b0801311a8a1aae16b1fa5048c542d62e4a2ab30b0c82464a46a08e8b79aceaec9bb14f358bb885db43ffe40d5249a8c6442fa60c33178f87e4c12a61f530f6982e2c14161ed50f0a858542fda1df505b49f484144216490b48524d62e4a176d0fd29cc6414661f930f5987fcc3c321ed505b48e7c2cc6b1793052987e4c2ca617d30f199cc64632152358a988f0cac46b57d50bb8508d62ee248352b348fc7c3be20a330b198d27c3f260c530f5985accdfa948358be9830cc5e3e1f9304a982acc3b666fd58474858629fab1d53048a8eb02afab5669306059f563c2a161512419a6943bea1f933e1285f4c2f1631910629858cce6316dd58bb6874f4167a17ecaaeac20042c96094b0ea587e4c2ca61d530be9878cc2aa6731930b45fb563ada16ad1720831d42a564fa4ab6ac74f4167a29cca36acfa0c19757ad5974987fcc1416160b0fb887d243f2609530ea996ba414660ab30f85830cc1766161919a6825c4556608e9052482124132a6d00a06ac5dd4682a17751c198c8ac141628a3216059d56106a3b50a3aac301c65a17b558fb685e8c1886084305fe85c0c1a063792a1aadeda4119d7d558b258252c3f2616530be9878cce6327c18a2aad9e943a4277a5350c9f95292ab318b0ec85c5563e121d910f088e744d7497e558bff82f9c2f1e0b8f0ac785e1c161e4b65054c820042ee217250bb68ebac7ae63ddf123f88ccc2e9a6c152a4a87e2417e2459504c785854fd4a1df10519858cc3c6671950fc98314c2ca60b530be982bcc14a61d73045c824c4854a0c810aa082d44198215713c7482a943b2208dd056e95d9419f2170ea2cac33343f862d8b34cac768c46e60bfab8cac200418020a330f1987e4c2ca617d30529879c4f52a0c810ae08e16af52b0c010aa082d441282098f0f10833345b1640110ea4821b44e4e152b15da5525610020c010f8482224138a1ee505e298c543b220be10560876241282156d05b6857042d5a0ccd04c785854f8ca0801398c90194d5ca4464b18ac24c43b227d15840085dc42e4a176d0fff82f843b120b6d06668263c2a6216310b0a9ece42e1e1df10fd282ec4144a0a330b19878cc964a0d0f0fc98314c2ca60b530ff98274c14a60c81066093b94f1d16c158400830042ee217250bb687ffc174a17a50452893ec3b220be10560825042b8257650f8482224138a1d890f72855b416da1e25051285ab4199a0d0f04c785854b5ca1fb10b18877c4146616330f1987e4c18a6165305a987fcc13a609730529832041982159d124193b963eba0add066e8276415aa1775064856b96f1ca6ae58bb682d4414e217d30fe987e4c18a60b8b0ba9833042b3a2483046e833743c9978e58400832042f260a530fc98594c11660c730fd9916945ca616fd21088310aaecb083505f88589466b60d1111b9876aa96cb090f3b5287b1475d63ddf123f87b942e9a5165127d85894cacb213f0f8451596180e1e070a95832ac2e360b1b10085459610020c010bb88764417c21e110b0887c2412821f890ea4858942b822d8b0b878263cbd4a15310ef89f19614661e330fc98594c2fa60a5320b4879c288cb3ed50be95e1962c661e3306298594c15e61d73045c823e280cb60c10bb85fe9612821f611eb3824aa9f4b177b21d25de96d4321d85058759e963eda17a30fbe917a43f1d6ba58600828443b1209411678855b2874b1ffd04215f6962eda0ba30af68258cad7175a58bb8877c4854a59a4a2d2c5db42b3a09a8acd2c2cb42d1169a58bb685a2c1716164b0bf6877d4f8497ea5840897a962e4a08c90aa899292ed4b1f6d0bd187eac2cd6152b0b559ec92d54b09310b1890a94914a1551265250a96100217710ff08204466014ca58b9292294119264a58596855c42d121fd3062982cca914b17710b929ece43be21fa505198ba843f316f258ab9875ccee4b1f930b2985f4c3c665d24bd92c56ec180e0afb199852c963ce609730fc98314c2fa616332e92dcc642ae16d258b92830e4f24a35610fcc594963a521fe10ecc5e49652421724ac92c5d443ce22d2905dc5c496119a4224a892c54ac3e560cbb0b039789654821d6cb712c5fb42c961f93066585cf2cc4b0a25397c518962d1654250f45568962b161d8b0fc98314c14661fd32c125089655123f28be12c5db411ba0cdd0b26530962c96094b2a12c7e4c2ca617d30f1996096e6320970b412c5c942eda))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8870ec887eac2cd6152b0b55856ec180e0afb2e605aaf618021fff3fee82e442bce0b17064b87e5c12ae1e8105c085fc4114e493d205e831f414fa38e10add942f62a5660bd84d587d82817b7b550bbd87dec11f6152b059587cac180e0b3b0ad5934f4a67a0b6d399ec7b343ec1533d8bd1820d413c60aad0bd6833343ad94d3d8bc2914f42f46653d96c0855b28a7b0835055685e8c5b022d8aa49ec205c907a723d0bc288cccdc797e3d84f1958f4180d6e3d841a918f4ec7b47552b1ec54ac3b562ee4a31ec20d4b4797a3d8e9183272b47b1f7b059582eac5dc9723d8bd1820d42fce583d0f4b87b343ada17ad04f18301c2a56443d8ed587eac5dc9583dbe5a9c474f6d1483d8a9e831f414fa1e973db485f9affbb17250fff942743e4e0aa70bd38219c12ce0b67047398a74134e72dd0f53858e4dbba153d3d04914b2dbbb1fff32ee8299cabbb7cb52d6e597763eda17a3041a87b343ada17ad1fe087cac13c616db0603854ac2cf6177b129f8310c2cea17fd0f2e82f52b5bb1fff05339c474d6c172dd8fff85e1414fa3aeb123f900443cce495d39d69bd74d1ba0bf10fd6969742ad968dd8fff87c2417120b6d0f668299cad9a16153e2e5bd763ffe1ee505e293574c89a0a150b0a8299c3d9a1d6d0bd68ff0484221f2b042185b6c2cea0bd4a6aec7ffc3f1209250b128c9042b4e0ba70a989457292bb172506629fa92a2bb08010519878cc3f2616530be98294c3ce2175105a89e1942ed20c80ad2ec20d46d360aad0a9582cec8eaa0b2b0fbd5f17610020c010b9285db43eda17a30fff87c24c89a088905c4827142ada1da70b5685eb42ea209e325928301c2a56161b0b3d85dec17f6253f062187ff411063b5319278569c153a095d0b51830e42fda0b1906118337415ba1e2104a085504f53a09d92b4e85f4c3f26179305c58320412621e4cab4ecfc7c3ce209311fc55ea762e4a0aa50412855c464822ed10be958a762f461fff041a9127414ce56cd0a9e9cb32a93b0bf10fd68d642893b17a30f66831f43ada7b550bd696b32a13b6a193b8e9c0b43d9a0c7d0eb687eb4f0e9771dac9687c241112792d3e0e855b417121d89045682624ba3a38e1228e5f4763f261772ae8ec56ec4d42152b0b81859ec2ef6253ea28ed44748422271923aa5a476dbaa7d552aea5c476fb4a6dd4a88ec30043eda1703042185dec11f6152b0f958236c1a0e67550ad5824843caa1f61051e87b042d261e6527fa5f0762f4617ad3dba830046c6a152b04d587eac3fd60b9b0f2d859ec2ef60bfb0ec88310c10860be10560856243b121e890b7e8c93c3ffa0883068187d8416da15c106669a1b4b0da4d6d3a76997b43e2e0cef27b6597b6100217712b7693db42f221f9105f385a5c2cae17570ff3879c4f6d217d33b76cb744dba956ed8bb882e8c188a0a450f228787c3e3e09ef0f878253c2f9e6d253db49ada4ead26dd4ba76c5c942f3e17bf0f3f8277c2b1e08cf04d790d542c7217450a949b75418b22ea10b2553db62ee2172520b68323c3a9e0caf0b1c85d142a520c590639829cc3f260c53051987f4cc1814d6d840085c942eda17c90fe4820a4156e1eb73774858e414e628d1040c505b6ad5a176d05d19ceb4f8da426d0b218790c12861543057687bb414c60c4f311c9eda42b9d426dbbd6910b2f8db176d05d185df42dda16cf0bc785afc3b5e38613836561b63b0a1d78b436c7db412ba1fa8b836c20042e4a17510ba2854a4d31a6aa5303a83202ef5b45ad36ea87b942d460bc53d3a976b42bf26668b9d6c5dc412964c250b29858c44ba15dad84008243c161e7d15303a8a0ac190145ad8400876143d0a468d06409bab4dbaa090f0b8782c3c2a62282ab756d3094abaa15310f3755ab62e4a168f041f82f7c2e9e1639229682004180217251b1a854ac13561fab0f2d859ec2ef60bfb0ec88310c10860be10560856243b121e890b7e8c93c11060d030fb082db42b820ccd0f6f9d4b43dca16a33d3a857e4ccd216af1dd085d442a52174534c68c682ea5b1e853412854c414dd452dae6491ca2f25b1ecd2112564b63f5a562d0f66875b2e25b08eb057585bac2a561f2b0b5585dec177609072e60558b618020bf10fd6948b4150263b504908fdec71c1522d841a930b42a5608db0f6d82f6c47f54c2d86009d0b63b561fab11549f302885b17252b6685b3c2f1e163936245c0b61802083530e690f3471c215bb0edd82eec2a560b2b0f9587eac19b617db0aed884fc3faa1f090fd68e1ea879b0c01041a9ed54ed4a177b0a958236c3db60bdb0fea884fc3e121fad33aa82484759561cd847582bac2a561f2b0bbd82eec71c27b54ab66c7ffcfb6a508d35668599ab59b28410bbd5ab36a94242cd33a65cb36a19a7b54a966c5ba42caa093ca166c5e8c106a48cd3daa8e3843b760bbb059587cac2fb615db0b039bd32919b17a3041a943362ef6152b0f6d82f6c180e6f4d8fea8278c2e0617ad0eba59d363ffe09a735a69eda43d4d6b4d8bb687db42f461fff041a85e1414fa3aeb123f8f77c80221f090f33822242c2a644d05c4827142ada1da70bd685d4413c655690603854ac2c36167b0bbd82fec10860c430ffe85ff4649e0a9d04ae85a8c2fda0b1906118765414d232630f6a59136106a1ee52a468200418021f6d210891d5410860c430a958220c1a061feb0b0d82e6c2cf60bfb192785a8cf4ea15f905fc82c643d82092904ae8250418d215c10f3c85944d31a0c810bc99dc9414a5698d8ff08330416a617530fc98314c14661fd3311a5ba3618020ac1189f5da3612624c2523129d0328d1b17710bc98294c3f2616530be9878cc7e3e73190ef8855c412e209510a9890b22a91b17030bd68210c2ef6152b0f6d82f6c3faa1d74a846da864e01a1e8f3f4095034ed4a570d1eef99592ae1b08010bb885c942eda0ba30fff876143d0a1eaf0b37854c449164c252312981d4e81a0c810ea885ca43ce217d30fe9830cc3f260c5304a987b4c1466173305e585d4c3ee61db305489cc644baa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab0b3d822ec15d616070fdd9c40ce7277d930f8498e4e73a26ba50ec85f64e17e27e02aec9c30042e4a176d0fb685e8c106a58130aa685d34e0c64913328987e2417e20b4d0f6f9684c3ada089317208752413c6152b05038581c3b561fab05fd82cac3e561d91308182a6c17760ac10b579810c1a2215c10f1082a6417fa1e5937be857644e4e0c9d061787a142eba0a6f0be2859a42a6243130bf687ca410324b138f5987e4c2f661e73194650c4e2c96094b0fc98594c2fa61e33398c831c2ca276363390985e8cb2271d6d04498f8fa92270c0125de9bef42e060b6d0eb687eb43b220ac10ec4973f2ac276dd50faa8592c778216b4ad09c32ece426152b38215c84e19760abb0b5d854ac16561f2b0ebd8301c3cf61ffb15b48c93c57a60aa2ac09d804ca026612331b19cd0aa02753433eda5804e180217250bb687db42f4608353bd19c18c92c6427d30919c38c3ada089304f18f8fc180e0a070b0387e2417e21d490a9582cac3e5660e31eda876ac3f560bfb054d82eecc2061d910b5782b041a226043054c82ff42ab21e590ae087884193a1ee537be857642eba1e852592830bc2fda0a6f0be2859a42b3a16d9040c85c643d661f930bd95c38e197653631eb95838e106a0b6d0eb682ab45c824f638a95874eaeec717710bc98294c3f2616530be9878cce63273639979877c2a6c754232cb158d8eed4a4d0332b25f58e100217250fa49158a9ac708010bb89cc643be245638ab890b0482d159638a959c10c2e9d4963a8b19048c2e9d51638400830042f4676a526819c10ccaca152b0f2d832ec3ada08930ea48764413c616110aac87964140e60430f7282cac2b821e21054d85764185e2f1f234683204693e6234b831c5c943eda17a30b1c828e42e9e0c2f05fe9f68aef4764a30ba79da949a0670430a958796c3a760cbb32b282fc49b467e22bed1c7c0c16063792b6d1d49f410014da38400830042f4608350bfa82ab42ada08930ea48764413c60be10b08855643cb20a07302187b94165615c10f10876143d0a468d054d832042d5e0a6f0aec85ca41a2a15310617993a4d04a3a9eb251c5dc42e4a16392a119048c199a23331d7587b7c92ba55230ef8828cc3c661f930b2985f4c18e60a533a91856943b22732384008300417c20ac1062c825043a5215c106405d48ef6720970aa91c5db42c623f1f317c9ca1411da0b290f4e82674ad8961238f5a926f28247452d2ee15f88e199a1edeaf11c5dc4e6321df10518831c2ac4717710b92854a42e8a3b2510ea87acc136625cb1a4f87e4c18a61df10bd9829cc10222e52aa11c5c943d0a1d85053785abc2a5217452be191564146609330fc98254c3d660c73043998f0aaf8717d30fe9830cc3f260c5304a985ecc14e61db331e1c2e64103216690f8c5770eb9923f1f0bb897324e4d21d292b348dac4123159c38bb892574e0fa55d4b8e1c2ffc2ffe1fff05bf85dfc3efe08ff0be387f1c18ae0a570afb8287c14be1dbf0eb39730c3eca0cc90b6488f7af9875e3904005730e2e4a17ff314182224e18658c30e9b82214f90558c38bff8258487fa0b8eb861c5ffc818631290e9b5030e2ffe1db10e909010c2aaa7c830ef485d34f08609c531a19cd0ced4a213eb9a1dfa04a687427d36ea58d0e180217a3041a92ef4d486177b0fbd854ac1656099b0f6d82f6c180e1eeb0bcd82cec3faa4e4330218248479a21574a721c3004106a1ec10b609ba34b7fa1fc306565a90e18867b5523aa854ac3fd60b9b0b3d8c93c3b0a4c4386009110c3d8216c10ebc5110ed0da3d1ebc21c5ffc2b5e31f51bbc9b752e08715bb06039c40ac0877fa506005010e2e4a17ff0eef9720c171e0c611f94824ac3a56172b045582aaca0fa152b059587cac195616ab0fd587fac1736167b0bbd82fec16f616070ecd87eec1886084338818ada42dfa324f343682b3c57a616390ec882f842b121e892dfe856bce3fa36690aa682a8ac50717ff26419f20ed4320b8eae41c5ffcbdfa1ddea641c30042f4617ff2f0182a043a421ea10ad090ff43a6e1ddf3e8187c243f12174d2bfe909f4127e6dd531da88f3418da1d490ec2891fc3dca1ec504f188284fc057d0384759340cda07152b3f015340e11d60aeb0b75854ac3e5616ab0bbd82eec120e71038621915f4108561038ec287f0c3b457e03841a910f2bc0743fd0bff9580cf4721d36ab01c5ffc3a4273fd049f9280c3f124bfca501c5ffc106a57fd0eef8fca418c2092b0b9582aac2a561f2b0b55876ac3f56177b0b0387eec1886084322be8bb928007080112e5971a4b9920c81398c88642affb174d3e5a9b75464557bfdb6ea8aacab7fb15792afe875e297fb44010f845cff618024bbd283e8e16a87fb17250bff87814110a5a390e9b5d7f63ab217fcaafec32142d7165fd840085dccfb7a1f9305908228456a571fd9a7485c92a3fb08010bb682ca43a5234a0af7ec7ffcadfa4afd0eb087e9aadfb17ff0fff827dc177e15670ee49232295fb1fff317e875842d4d62fd8fff963f43ac208a6ae7ec5e8c7c7e09e325de91ef4180e77b53daa5e3f63bea0a4cac7ed99f42f0a3aeaa47ec2ec42f6215513d9c583f6119a61810bd182334bc496f7d840085dc412a21d51198059df61002179306798c8c419016b7d8f198fa442fd9737d8bb89fa943ce2515d0ef885f4ce63209ad0f889b5a2aafb17510a98859c28afb1f6d1e9885e8ab2fb1fad0f845a5f6119a5a7d05b6875b42a5608ad0fd685dec41e16e7d8fc98314c2fa6163322ac599f618021e610bd082502b4fb08cd05b6875b4115a2e40a93ec25c4c46a30b2a13ec20042c96094b0ea5930943f2616530ea9824c42fa61e330aa9988d41901707d8618877c2a0fb092b0b95854ac3e56177b32ec5bef619761ebb0a95832ac19f64754a3dec5e8c106a17ad3f1e5aef6106a763ca5dec7eac2cd6152b0b5582bec8ea97dbd8bb987dcc3f260c53051987f4cba4965bd8f8487eb44f8a237aacdec30043bc21d90a4dec30043ffe54a138969aaf43bc2) (ReplayFast.packedGroup 6 0x84319278ada457a660eb2875857343d0d50eb8ed89bdaac1d717a313e0875b2fed708cd1ce88b942ded7733d055153dae2e4a7e0b20b585534d6d608850ba69c42ad6d7736b116482b9ae6d717251164939ac3c0a170506828775c17ae3d731eef891fc46660b6d32d587b143dca16250f129e1d468fd416ba055982acccd63f3f2735c5f5c166e093721b9599ae2e4a1e0505d287a942e0a0d052a55828dc17ae1dd71eb98f77c46664fab3a35d0f34ac5a65ab0f84855b4138a74b30bd6854ac84221feb05cd859ec1886324f262153eae2c6e17750e90952ac2c6e0bd70eeb8f5cc75d63ddf123f88ccc93560b6d32d587b143dca16250f128d1facb570c010ec887624158257650f84526aea5821e950b0a82b543fe6080b0fc98314c2f260a732d5587b143dca162531b156aae180209d70ec882b04aeca73230f8485bf4138a1d8906218e8fc2ad954ab9410824ac2e56152b0f95832ec2ef6160710a88fc82c1573f3f0573502ae100217710b9285db43b620885388585a84c246652b0bc887e442cae09970f3885dd42fa60c330fc98254c2c960a0b36ea8bf92ca57176d05d190b2c2afa1d7d05be82d8c2ec6153f0bba85c949b9616cf3415832ec3d763d730a95832ac3b0a1e850603833ec3b5e1d6f06218210cb426174515b483334125e16bf0be2854c42ea2737cb415daf2c2d7e161524ae93f2c116a5fe90aca91b2c15a94fcb858585c2c3f260c530bc9828cc3fa64d62b5e5c333416da1d6d04568b9042a561dab0fd59c9ccbaa54dcbbb529602c8b9555cb8f4a91b2c13a945cb8f4a91b2c15aa16150b5f8333416da1d6d0a9685ab4bd970bb50f85876443f260be10585832d28d971ff3050596b2e3f2609530bc9828cc186662cbb98c9b68a8597177105d19982c188a16450f2285bc418c61e630ef785dd4c1160a993b529340cbde6580b2a259ed2cdbaa164b066687e4c2fde1ff329b95ed2e682a3ebf0ff98202c1416160b0fc98314c12a61d530f6982acc3e16164b04e587b2c18660bb3155987a54c2960ccd0bf75852e10020c010b9285db417fe1fff0b0a94e2c2a5a156d0b5687644158209410ae08320411220b51063a855c43c061fa50b6e87862a8970b6d0eb6854b4b31617ef0b0a87a5415aa1ff304058282c2c161f9306298254c3aa6179305598592c3d960c3305d99b7543d2a538b8ec898e2e1802176d05ff82f841582241104a0877f42b8208ed05ce942d2b3170c010fb685e8c115a1f09172087a5410da1d490a958764413c6177b05f082b04140e160706218250416561f2b0b7e8796417fa15c10f1082a6c177615d9064e85f3c2eba280928458ba4c682a2ab2a845def4c1001608b840085c94129e7b690b1c9b7543a7a0b3d0b258752c3f261d53063985dcc2b9615533292832042b2a29cd0b0a85fbc13860ccd248587cbc3b0a718105f891652921715290edc5c42e13de169704ef82f7c86e57e0b86308fca41256172b283e97bcce5e5660b8bb882e8c86e617cd0fe6820b4185a0af10f788218c2cc64c0b1f9f824da98171db1300585d3413be712505a6822fab0170cbb0f5d854ac19560cfb38215802e17fe1fff277982a643a425ef31f948277cc246163f0bba8faacdbaa0b3d0b2587e4c15a60b0b0b65877f42e6a0cb5048a83042abe717751f559b7542c961e4b0ea587e4c18a61d530ff985e2c2aa64b72af79c24acef6a75d2a779c5c94119e16393679831847e52092b0b95941f4e5e7152b0f9585dec15d67d93232987c22d9e709df3c0485a84dbaa164b0f258252c3a961f9306298594c3aa661230ff985e2c3c6615531f4085dd496e557738eb699dce3d760cab067d8310cb4260842a5b9c2004fa4255e8a9b9c7a542c2a0ad4a1b9d9ccc2ef61f7b067d82bec2a560b2b065585aac125608eb0af58301c17560b3b0f5d859acdd661db13339952cc3a42154d3091599cee8e60b6d0eb6909cce4e643b4a539c78ccb38572738600820d417e23636a139db1cccac97c738ba682d343dbd6c738aa48752446a574738aa6874847e52707332b282fc4199a2e411f285c1cee68617710b9285db42dbe174f213e858e4c946412304fe857f42fda0ccd0fae823743dbe495d26d9877c47e3e1631394290ee29b67172505d1828cc2c6615330fc98314c3aa617d30f15820acea4608e3063282a9474156eb386008748450423f29051b912cca96652b305f8996f44552463ca959c7c24199a42b3ba59908442ada0b8904c494472e96717ad1b1a552ce2f4664b396c0875b2896716370bba982cc16da1d6d21da82fc45c8160b38aa693ccccaca1f8905f89b74a9e67172504eb858e4dda5673386218210c2dfa1ffd1f9f9ccca9667163935b05ccce88a672d30fc482fc4ada616370e909cf4cd26672130600875b45c82152b3a165a4ce18021f6d0bd19da94e0860bfd3ae9854ac7b6a3f29065d828dc16da1d6d0bba854b411261d490f4a8278c3b220a070b0382f84158215590f2c82cac3e5609410f7282a6c177615c10f1085764193a15d70bae8a024cfa61e8505eb9584c53e967d384009374cf7a76dd5059e8752c9faa29ccb9e9c5534d3a675d31f94828dc2eea6dd3a4a99374e7fae35b6bae9c5cac15561f2b0b558581c3f767102b4e9c5c9413ae163937698fca418c2092b0a959f64adda70a370bba9254cd6c156d3860092ef48eaa7b550a958764415827e02b969c5c9486a64bbd283e91d5411067b5524898fca42a5615d704eb85534146e1feb05cd859ec14726b6119279b7542c96712d0fc987c2418e61d91060082f8415821e890ac49c7f4d0da586d0eeb50d4e2c6e755336a95754ef2a60c00b6a9c5e8cb4265912baa9c55343a420c0130a99e54e97fa1f0905409f40a92a71d3d059e8cbb4a5816153a329828dcc6c61e950bba9fa043a7a0b3d15f694b028ca73f290ad0824ac3a56172b0555854ac16561f2b0b5587eac2cf608bb0b0387eece2066392a229c7484bb263f2906308568412561d2b0b9582aaca0fa152b059587cac2d56))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010b9282e8c3e12088919208f8fc3f8a1fe30f248238c162208c50b61832043f7208c10b8654f1e3eda4e7b2d3e983f4188608430a958581c17fa0adb05fd87cac17760c9d041e87f7451ea0bd4b0e3c7ffc14ce16a1266357b1e3a424cc7123f9848c9d0e1f6d273d969f4c1fa0c430421854ac2c0e0bfd05fd87cac2b460bbb16b05331e3ffe0a67309197fac2ccd44c7b46387e14de8d58c78e909431ad18f1f85123f90e1ae18f0bf13f035431e3e121f8913475031e3ffe1f8525239bd1e115a71811720855242a560b7105fd822343b456b478b9282a642c724c870ba485694a48e154d28a35b51e3ffe1dd104e88769c3e121f892b115e51e18021f6d041a8797413820c94a8a3c7ffcc2f60b6d0eb69191c194e0b4d0f3385d34850e0a66a323c7ffc3f0a247f39239291eae0e1e66b923c22b4a5f552478fff9b21c6d92617b05b6875b4bb0e0a673cfd96b742c96094b0ea587e4c2ca61d5305a9878cc2aa67319065387e147bbe247f31c38799c115a7181172087e242a92152b12bb8c902c70f17f521c3d3a1c3f5a7e06aec3c7ffc9e760ca7398c828cc3c661f930b2985f4c3d66177305299f30cc24642870f3395a1c48fe4e87a5fd9906aed0f23730bbd55a1e3ffe1d850f428769c174e15290ba8820642b7217790f3850a1e3eda17a3041a996ead90f1fff2c435321e3ffe51fb0f339821c2a9a47bb2c43c57343d9a0ca705339e7ecabb96087a3dd8db243a4247070fff95c1c169a0ca6ab83c7ffc9e7671faa383c7ffcb80e0ca7279d96b742c96094b0fc98594cc2f61f850e99878cc16da1d6d1eef891fc2a5a7e070fc48552464820b71040885944d2757e07860087c2413120b8925fd82dc43dca54b30b108281c2c0e0b2b0f95875ac4e6a17f90ad85f01e2a562634ae03c76c492ba5ffb2d6e85554c2f60b6d0eb69401cea467b39341297322a00f17713a9185f4c3f2677faaffdc252c984a165325395dfeec2460a331eef891fc97f61df10fc487c2297f717a305f882e2467823e3ea1fdc5c942e8a1751240c9d6929bf71fff0ec287a143b4e557d05d35e7ee3ffe0a672d6e8e2844b9971fb8ea68299aa3f777bb0aa691eec3a421fff3a7d8299c2e9a1fff065387e14c2f60b6d0eb6822b47b6a52fb9720854ace3024595052d875243b8a1ee4ba7dc7ffc9cf60c43042185bf4de76787b0b9287db43ffe08350ec287a143b4e0ba70a9485d14af86417b30bd969f416da1d6d34be983f42a5608ad10788281c15b6167b0a9885ff43f120b2b063887fb43e2a6f7d066d82f542b820954b0bddbef4cee5417b8bd1893c4e25a08932bb9539ee2ef60cfb0a95832ac3d765a7cbd3dc20042c96094b0ea587e4c2ca61d530f59831cc3f661553040c859a42ad21f19329283202f0f73d73123f8b62ce3025a7d0ea482fc42a561ee522ca8296c3b894fbbbb9d83002ef770ccd0e909aeec8f771f653dddc2b243d9223deb5ddc7db42f461fff041a8db24d5765add3d5d8329cc24667730eb6996eeb4fa152b0b3d85dec17f60c4304218c93c2ffa60eb044982a8c3b461fed050387a14165615fb05915eaee3f0a3aeb1b445aaee2ee217250b258252c3f2616530e99878ccfe761f851eb98b62ce3020b6d0fc4855242a5a1df105b883314102216510b445fcee3ffe427d06535bcee194e4f3b95448da22ee771ec1343655cee180217250ee4987ac9ed60b91058b87e5c12ae1e810bf882824a3d61db10442977acb875553b85dd83272ca7708110b9685a22f27717250fe282be2d2771725066285a22e2771eb30ed987e4c12a617930519830cc9c7715710aa89358aac77152d05b6598ee3d660918a31dc20042eda17930b259a322947717251d92854a42e8a1eb31f6c826cab87717250bb687db4174617a3368d92c6ca136159733b982db43ada152d0b5685d347c7e1e970ff182a4c11261713042185dec3ef608fb057d854ac16561f2b0b558546c193615bb05d58206c3e3616db0ffd89cd42cd661030551855943d0a1617046187c341786091705ea821a4193a15310e9085a542eba1e3d3e8d9f3042dfa0a99272d9796c3e52099d286d87e4c14660bcb398c8238c118a70db0ea882544993570db9e94831c2a1b71725056985f4c3d6617730585830ac8eb60c710ad287ee28eb7172505d187ffc10e21d5104a88304448520ab504da9256c2ad23831040c8234c10ca09a5062985f8c2f9608e2a4adc20042e4a0c8137be8214c3f8a4a5aaf2dc5db417fe6e24a72dd616ca4b61d5104a89326c3f261eb314fa9c26a94b70c530f9987922a4b717250bb690c4c2fda1f29058a9226c18e208c90ad29326cfa3a1fb8ac2dc5db4ef3643130bf687ca43f3a0b4b0fc9828cc179673193f8d5de6e3aa209510fb685e8c2e9a3e3f0f4b87f8c152608930b898210c2ef61f7b047d82bec2a560b2b0f9585aac2a360c9b0add82eac10361f1b0b6d87fec4e6a166b05518559411861f0d05e182f5410d20c9d0b4a878f4fa3616fd264d87e4c169630f514b88a1c2993708010bb885e4c3ea60a330640877c416223830a44dcbc7ce1371fd9060b5426edf7a1d6d0bd6973f2fe370ba30a98973f418e21fe30fe98238c18a61efd056185d2c3f394b1b85a682e5ae6371725398c9788c3e8a59a4be8ddf3047dca0b58b68ddd46c3a426122ba8dc5e8c2b2e7feb0f4b99dcc16da1d6d0b569906c2fea5cfd044985c4c108608fb0f9585b6c3ff62735308182a8c3d0a16170f868245c17aa15310e9085a548c4a1df5062682e2cdcfa178ab20dc20d490361f7b059582cec1559481b841a8210cc1d60aad27b18301affd716a12ff5c5dd4a7d56feb8b0a96fac3a7a0b3d36ea8a7342b2a55d4adf5cd0545fe615d513b19f58aa7d7427d236587a54fbd76dd504ea577ae2a9a1ecd066687a5c172e16a10b0a909f48d96612336ea88d442b2d51eb9f9f85b9ac3d70c010b4087604b37a1fab0435831ac14d6166b25de9da942a560b2b0f95832ac2d561d7b0603879ec2b561ffb0f5d82bec1886) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798f860087db42f4608fd067e8d8842ef60cfb057d854ac195616ab0495823ac17b61ebb0b358250416da09210ec8855d43b121d3f0f8487e24aff96c8f8fb685e8c2e9a460f2d87854743efa0afd1b109f6d42ef61f7b067d854ac16560cab047587c6c3d761f0905b682e24712676b4ad87c7db4cc1e081d0b0e87cfcea1e6d0f047787a146a3d6d0f9a458e3bc165d750f8fd6875b419761ebb0a95832ac46f60a6b19545c43e71c215bb05dd854ac3e560cbb05758581c16da34210eb65983ead9a460f840085dd481aa3174b507c2ffc2bfe1dff0eab82c7c16be0a7f057f85bfc901e4cf6ba07c5dd46829540f847585bac2a5616ab065d8241cc965480f8aa694d0ced1a56f723fb8245411526ff78bb69f2d48d9617ed0eca87b528fef56f7048a99edc2e4a0bff236588d4451621ed50666876543d7e683705a8824643f4a0a390ab89ece42fa61fd3241a968943f260c53383b85d4c171a0cc10e9a83432adef080105ff832042f260a530fc98594c2fa61e33398c825c42ae248fd066687afa99ef6cb70ba694d0c10027db5373b82fa4ea6e1f930be9822cc3fe60b0b2cbb9ce042eea6777061099ad463216777840085dc42eda0c8105298554c2ca61d530f198242c3a9673190bea825c42ae2163137be9bd04866e3f00acbbc20042eda09150ba0822a43daa157104ee9adf4e6316e77840085db417fe47b70500824548d9623510f6a82cfc13ba67b7363b920d4846a3d01311a5b1de2e4a15310b349d0dc2d5a70770fc985f4c3d6670b504b85c1de2ee217250fff87b4c1466173305489cc643be21fc50f2459ede2fc264e8a3dbc2004a76e1fc10610930948c4a4f34a9dbc20042e4a176d05ff832042f26085305298794c3f260c530b298254c2fa61eb30b5985e2c3c66098b048c9cc64147209710ab88fc7c2a6248fd2bfe823a43bea0b3f0f6e82774109a16ad3a1b5f2de2e521f2914385b2dee06e174d3a9b87e4c2fa608b30f5982c2ca68608010bb885c942eda1e190b1c87e942ae2174118c88320414a616530f198242c7e3e57fd0ef89bdf42faa43378544832242b521e1505ce82ad2ea6f1793051985a2c1716164b398c9b754fb6a5a370efa85db417fe46cb179882cfce86e16ad3e9096c846a9608a93330568de1002176d0b0a938ec18660953050587b54172a1d951a1983202e86f0c010eb6832ec76fe152b054088dead06f1eb3372c9c4eae06f174d213e9b7542c321eb30ed987e4c12a617930519830ccb16947d7840085dc4b3ae6dd50b258252c3a9643130fc98594c3aa61e31051882d4c3c66155306408d6c43be159d7840085dc42c321eb30ed987e4c12a617930519830cce6325e23063887dc43c623db0bd6bc5c942fa61eb30bb9824643f4a09a5063885de42b715cd7840085db43ffe7b172ef385f243f92082904c38761c3dce15e7063b82bdc3c020aa70ee49f82c3aee7b5725ab855342e9a4156bdabc5c94110a3f3f056b52d5e2ee261570ae682b5c2d4261230bbb8333411ee16152f3387fcc14161f9304a9828cc186673191f8f9cd8ac2af7e5720abc8b2415ad7e578ed885a84c24617770bba985ec16da1d6d0a9685ab42ee217250fff87a54952e6f972f3387fcc1416160b0fc98254c3aa61ed3051987c2c18660bb31f8f820643be20a39044482244fda96f97860085c942f461615061a828d411ee4d6d04569da949a065ef31eda8b9043e12152b0ea4821b42ef61d9104f18310c10860ac10aac87964140e1ffd04a087b9416561e210f4282a6c2bb21fb70adb828e42f8a0819160885b62952f78972f338585411ee08ad1720854ac3f56177b06218210c2dfa1ffd2f655e25e2e4a1fff0ff98282c2c161f9304a98754c3da61f0b061982ecc85a258e7040c828e411217b17840085db43ffe15e50ef282f94168e1f470f8b8325c19de179f043387724fc1649170b4f5e45e3be20c89054487cd2922f177131f39305cb82e15cd0666820dc3b3e16a130918267c2eea5e670ff98282c3f260953051987c2c1866731921689cd8ab82f617b2b1d9105a982f17250f0282214b4720836a20bc5dc4fbce1db10b509848c133e1775056a87fcc10160a0b0fc98314c12a60a330f8585c2c18667319216887cd42ae20c890ef858f9e2a9a174d3ef3c8b24106d5de7840085dc43ffe7867068082b842dc21ee104f08578413e21f0706438209c2a4e1dc93f058331ca1ce72e70ba69cb9c2d42617b05b6875b42d5a52e6b973c8b242d0d52e7bc7385b1c2eea1e952c7387c2c11161f93062987fcc3c967deabc73dc0b4d1cd58e78bba89702d1cf4bbd3896958b4876950e78b9285534a8ce15cd0b4385a84199a09c70b0a9b99cdbaa164b0f2587e4c18a60c730ff9825ccbcce16c737de9c0b4e25a562d042387c242c7249670bbd854ac856549678b928310c108616fd390887c943f315e678bba9eba2dccf4c672c059c0b42d8e17750f4a88d443fe6080b0fc98314c3e16170b0bda9f19e3e6a16ad0a96855b298cf172536da8211aa8cf17250442857342d0d786785d187ffcc34e15630eb182c9c2eae08d7047387724fc16083f26d385534fb4a5ba7271c9ae9ab74f4ba735d3c5734116d4ba78ed885a84c2460ccd0b9f826fc2c2a6da7a36588d429b4f172528d3876c4110a16a10ba69f694d34f61230b9f85dd4ab9551a79164822dac34f17250fff95cec3e4e08a70bd38259c16ce08873a5387814110a0ca70ae48573448fe3d731eef8e3dc6d920b6d37a390e1ae94f1fff35a38269c9a06580b385382b243d921f08b853dcc9c2a9a1ecd0fff8299c199a1e670b0a99c9cae4f15cd065359c9e3b6216a13d93df2d48d966dd511a895b32e64f1fff1b6482db43ada152d0b569131c194e6927229385d3414cd45278fff82d34a78e1e66b493d7b1cc38e17250fff876143d0a449d0ed382e9c2cce53c70f3385d44cbfa15313e139f30c2f263d2b0fc987d242fa64dfabe13d1a34b44a1e710be987e4c1466173305e59cc64e04e0bf13b439206ae04f) (ReplayFast.packedGroup 6 0x79bf3bdf827bc13be0bdf061f85f7ce2164fbf0540999fc19021793052987e4c2ca638e10be9878cc2b7617bb1f8f9cc645302152b065592d3c2ae2175b0b1d85dec14761edf0b288254473120bf5066687a343f8616aeb33fc3004c24638e10add876ec1776152b059587cac3f560cbb0b3d85dec3bd608bb05758581ca0fe0c2f0ec885884cf7e092511a9541fe5e3e3c9f311a501fe3cb61ee50f6282714fc054fbfaee783002ef7f5dbf2bdfd6efc7e5167bf8f84878443b127fe8addfc24ac1556152b0b5585dec3f76362113409735abb7f1f6d0bd18750c168655bf863e87b34ec7e0aa2bcdfc57048d7e61bf3f5f8227c3dfe72beb0dfc27bc17be72bebf5fdbafc123e6abeb75fc3004e57e097d2e6b9b73c4d0146bf8fdf825fc13be6abfae6b92afe6f722680b95fc7db42f46573f0534879a42ad240bf0ea182d0c3e860c3f047782cbc144a0c7d0f4285a8c100a3d3f05fd502feac7e17df053787a14466632a9302155cfe18026b3f061f85f7cbb9e710ab59fd4cfc3d665acb0ed954cfe2e4a1e190b0c87e94194a693f0f189309412e217d30fc9855cc19e678eeb49fc7db42f46563f0ea182d0c11de1ecd0f42831f41346763f9c5c82feaac7f7a3f05b787a14a9517a3f863e9735ab47f0bff0aff877fc3aae0b1f05af829fc15fe16ff0fef87db43d9a583f04de87ef46f720c9cac1fc20042e4a0bff213e92a7cfebe16310a9885dbc3d0a72df0f5f9a0dc969e48fd3a6f8aacca1de0c810a9783454144a7f4905b6854b4d5be0baf2cef855c42b4a1fa530009597ab3bf176d05d185f4c3fa61f930629828cc15661d8b0ee58c88411d2170d0bf0823b42b860be32f525ab7e57b21729211a5cb7e3eda17a33d0f8768c2b460bc30a918748c6f2574df840085c94d06e4b4f0f0c8586419021fa504d282d04bd4a7b38a06fde87cc2057f5f840085c9417fe462531cf85f4c3fa60c33178f87e4c18a609530a9785e4c14660ab30ab9833cc17160bcb0fb985d2c3b661e3906409fd243ada16ad332f95a7cd33e1e1905d785dbc8592163905129597ed5de09ceb32fc5c942eda785f0bf6823a41152091904d29d17c3aa215b90fdc87de43d8678fcba2fc2ffc175e08b90ec29217af0bf176d0f6e827743c99485f8bb885db417460bff0eb485fb4162a08a933db877c4f2760c230b118568c11c67a1f0f7e87afc19861f9cb1cfc20042e4a09710f388fc7c3f4a08c9398c8fc04146617410fc9998ead33f17250be9830cc3f2609530ab9833cc3b6608b90f0c8329411f1569f8400981d4190217290ea88a92c2c314a9f840082ffc1402093123129487c3d7e1df53d0f9840c175e651f248f9227c2edd589f978f8d27cb049489f8bb691c7c3c4617ed0f94858643d661db30fc98254c14660c3322ac51c7e2e4a5d1f0be9830cc3f2609530679876cc3df20ca50f0c5747ef56a45590b26858cc18a6178ab28fc7db43d0a1da30ad182f0cac3d491f8bb687db417fe156905b485dbc2fda1e85054e8568cac3f15230e9189a8419397a1f85fd87fec2a561f2b0b5d969f2a43f172505ff9a0dc59ca152f0f1c97fbc12e21e710fd29cc642ea21e192e3482ebc2ad209cf0ec287b14cc4a176eaff7c2ffc2fa61fd30fc98314c2ae60cf305c587d2c17961f7324f7855a48c76176f065c8ae743d0a0a2504e792bbc168a1ec505d785d443e5215b8a4f7c5c9417fe1e190b0c858e4194a09a504e79e3bc2ede0cb90f4282894a5de0baf3577c7b1495df1ee51c5c8796aa5df176d05d1964943e5216c30bf68238c18aa0a230f268244c2bb978ef8bb6823e43df208b90f118f3c2a1df0bff041c854e43c7209190f0c8273c2a5e096928fe59dbe17fe15550b50925bc2a721e390f9c857fc3aae080f058f82d7c14fe0aff04e7854bc2e9a5343178f8972c693e62caa4b7c20042eda0bff293785f243f920bf704078283cb9ae153d0b0c82ecc3aa6160b0ba6952bcc2461776a937c20042eda6a0f31d7857943bca0be50f8b833bc2f3e095f046f9ec5c2a7a174d0f6a87fcc10160a0b0fc98314c12a60a330f8585c2c186673190ab892ebcc246099ea5d7c5dc42eea42d13c8b58ebe174679af05218558c3ac6175704ff9735c2a7a174d34d35e6be174656af04be82d8c2ec616570f7f9735c2a7a174d2365952bcc246153eab57c20042ee264af0bc887e443cae1f572e6b854f42e9a1e7106198254c1416612304cb952be2eea4090b257d4cbc2a7a6dd50b258252c3a961f930b298754c2fa61e330aa985d34ee5d4f2f995085feaee5f17710b928fc7c965e0cf1057882324d1694b2f90908d604ae75532f8bb882e8cc39e0c450b228247c113e0c632e6b85d34879e4bcf048a8e384c24615bb05dd87eec3bde152b0f9585aac2eea1e9511a89d03c3f561e5b065d82bac15562e930ff98202c1416160b0fc98314c12a61d53055987dcc3d960c3305d996f3c3e5e1d850ec891f3c129e638b0f62878442a5a1ee50f84875242ad947cf8b92858e4d9815bcf8ea885ca42b714bcf840083204e81e61230ef750f3e180215c12ee7ce384db9f15bb0fdd854ac2d561fab05558e16af39f0cbb0f5d854ac195608eb053599592c39f177105d192b3c3f9a082d061687efc12fe1ef10b3185d34abe661230b1f52b3e2f465a4f0aa694d3c15c608010b929f2d48d960ccd0adf85854d06e34d137fb87b5446a216950f9f92d3c19022ab305a8822a4165e67b7048c8220c3f4a38193a9182f846f954b4f8bc99fed4eec5534f8fb685e8cfb6a514f0fbe82bf46c42177b0fbd854ac165608eb0f8d87c24ed6a714f8ae28e24aa29f08010bb885c942eda660f2b6682804122a1775191585754682a7ad4ad27c2004d91e0a010aa082454f31e438f24279735cf64e7c731c70856ec1776152b0f95832ec15d66180a427c5d348d965e6737fb87cfc115267b73a1b85ab46a3e1e850ec2823bc3f5e15311a459c1dc3aa21f933d6b91f5a871f750f26c787cfc2e9a6da6a6c7c5e8cb9ae38e10add944941775))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ef0add854ac3fd6171b0f2d881243d0a086f404087f3c11060bef199f8553c16b2e1a1043463e874742d7a16bc0857bbaf433f290630824ac3a560aab0a9582cac2d560cbb0bbd822ec3f761d6d0621829b43eda0d03064e82ff4fc05a3a18b92a46847e520c61049582aac2a5616ab0b8d8796c2ef61fbb102487a143b0a086f0457b4684147229f50be2859a43d661f930bd9879cc2db21719054c9f80ba3432d090fe764687834215eef0d0c30042c223cf4e0d0c5dc42e9a46cb2a5782fbc11061fcf178f8f27c7e3e731936d1877c42ae2468d04a888124115ebd010aad6ea870142eca1042185dec19f6152b0655824ac19361d5b1f94881242bde174d6bc087a1410de348b0bec87f3bd94308350a9e831f42bde174d2365952bc71c20abd05f7856ec3b760bbb0a9582cac3e561e5b054d8336c2fb615db102487f543d0a212f04378d22c3f9d80a18b50857bc18fa24b9042167c8618021f6d05ff87ffdb6820bc90614828a42c5209e70ef3859dc2aee1ef70bfb87fdc181e160f0f07826042f020a1d048e85a9ce36a0b930afa87485e442154d2365909f43d9a0ccd05bb833dd3242d781341b92d3c3eee2ab37410876dc1106084305ecb648649aa177acc90c5dd50601e921841a874ec1976be20c490c20d43f061f7b067d82cac19561f1b059d87aece29ebe21855682db3bc43171b065d875643c2260e2e710c5c942f461ffd0f4182d642aca166504f182c4c100a08770be2859a4962629f4f510c5e8d544334e16510c5e8c71aa1dd8f910c5e8c106afc210ba682d3416ee0cf7063ebeb03f84308352365909f5ad820cf7341b92d3dd042c7c10603854ac2e360cbb0b3d85dec16da481b062187624171275fcf410c20042e4a153d063e8aacc16ee1db70b0a952bcdfee34d10f6a87ddc19021695044182d4411523819048c99edc17c21fa53d9c833044f960970e3e0f4f043d760cab067d8210de3820b776bc08aacca95e1db7044187ddba7830b6d0eb685ab57b82152b0bbdbf706c1d60842dee0c5dc4193654b30fbbb68043cca1d850f4285edc10ee17510a98879c42fa61f93051985ccce63289c10ef8a48042bb21db6c4e0c2224c1c5f1c18bd1820d419760abb0b5d87aec2a560b2b0f95832ac11b61f5b0b6d833ec152a084305ea8f34412a9d6c18bd1820d59982153d36ea82dddf5834e7b3d0f8310c1086acc13075b3d0419760abb0f3287a142a560b2b0ab5857ac3cf609b12f748224c2ffa0b493ce76b307498217a2e660c5e8dee820c7d273d9e87c1086c0c15260c301c140e09070a9582cac2d560cbb054d82dec2dd60b6d0eb6822b411261f090fd68752468a1c0c18bd1b3d043d0a468d043b854c4b13e34e10edb73d062f468f4191b08568bee830b772a5787ddd2e8360bd0a958301ca96616bb0f95856ac3ec1db4185ff87ffdaa820b910af382c5c192e1f9704ab8555c16ae08d7066b8229c172615f50f9c9735c18fa1e970b5085d34ffd649bd0acb755062e4a0bff0fffbfc043e4e0aa70bd38219c12ce0b670bb387d9c11ce0ce705c9ba1042d420b213e618299c2f26085305298794c2dea1f9306298594c12a617d30e9987ccc15e61e3305b99cc6418fa1ecd2ef385d9412721d390ad38269da5021fff05a690fec3b4e08b95a2089cd43e5616bb0b03952cc16da1d6d0b33854b42d5a920159008c903688317a30fff8308d40820ba70e918548c586ab8418fb685e8c2f863792f420e76042a7ac3817fc0621062cca0925051287c242d720bd10f3c681062e4a17c50b34833e3ff031fff70c09779c10721765049c874e42b4e09a74bc0b5e062e9a5342cbc0c5c943ffe0a6751c08799d7d0272df3d0f8769c174e15a30a9485f142cd215310611820645a621ef8d1c0c2d34effdc3818fff8553484fa6dd50f668299b3b031fff6f408769dc302d9810f6687ffc18fabe812ef38799c107209390e9c82d356301d9818fff8299c2e9a514f041c824e43a72b1818ad38269ca0fe4002f0c0c7ffc16ea16f51035bf40414cdbe81863e9037bbd0317250fffb320414ce16f50f66831f4bbce1765049c874e42b4e09a7178f8ec944b961eb304d98d27c3f260c53067982ccdb902d2818f339e87ce5be15a305d38308c2f8a16691851772062ea24a3b2f1182044e635cc818aaaa1205490217757e80752062f460c07163a8278b4903206b0ba69453b09031fff049c874e42b4e09a7178f8ec944b961eb31a4f87e4ce6328081251d875442e9a7218c040c5d346915ff0185ffa740416ea325312d5881ac2bea16a10aff8755c101e0b1f05af82bfdfa01c7018ec287f0c3d45fb018f428201376030c990bac76c06180e09070a9585aac197616eb20c0825b366031f6d064e879f42b76152b053d70c0617863792c180c7d34dfd5fd018ba694fab7a031f2b0ffd9840b3a031d930fb685e8c17fe676f4b00ae8042a9a85010ea182d0c95fe1dfec280c2ffd92021fdf0befb7004f8e6710f0bd17240617fed1010b7f831f5b801d10185ffa3805b8020b4d0f5f8fca41256172b0a9587cac19760aeb0b03983f31c033f29055585aac3f768200cb00c2ffc17ee080f0507875dc3e726abedd00c74853801da018bd197ba42e262e410ad192fec6a2a1ffad900d0a942aa2693ac900c5c94104a16310f888792304031f6d04de87ef41939dc018f9c9cbfb38030bff317f854f4fbfe08390bb2854e43c721f3904e7854bc2bfe1dff0eab82c7c16be0a7f057f85bfc3fbe1ecd0bd182ffcfe921d6d3bff87afcf43e15a30b898278c2c0e29611f945dffe1002683724ae92d3ca7fe0c8105a8834543a52698ca9ffc5db412621e69277f5f7fe17fe66ff0eff85bfc3fbe1ecd1f94820d41256172b0a9587cac3f561d3b065d82bac2c0e0b6d307e8b4829dff62f9040c85674e50966ff8fb685e8ce5fe1d4305a192bfeab7e0c3eb97fd735caf7e17deb17fd68fc3e7274ff0b4b8795c3eae6abeba7fde3fc12be08df355f85a7af1ff70ff0521827fcd57e083eb87fc20041802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6d0bd182ffc3ffec1310ea182d0c2e4e0cd70eff8339c172615cd0fc28a0841256152b05fd87a8b426315590ec8704c617fe1fff731882b841612170904438761c3e8e09270593966f4172638b330d3798c617fefa3105c982d5c581dfa318fffb28c5a46217170fd387e146591ca318fff8215c2ace2b091329748c617fe1fff4de887c9c114e0aa70bd38219c12ce0b670fb38239c3e0ea0d12e6b855542a7ab0310566be0c34863540f0bd1710c6106a6e8d3b347e0c7b062248d065d760c62f461d6d0fc28e384e3020bbb04368f8d360631fff0f33875351fa1e03185b585dac2a561f2b060385aeca965dfd18600826ac16d617610b1082dc31fa315cd0fc28e3847ae63ddf1c7b891fc2b760b6d0a9582dace18e58c6cde8f374517a1ebd18bd1820d4155a653cc5e8ca0841256172b0a9587cac3cb60cbb05758581c2b9a1f852a5982db43ada4bfb65a87374617fe51eb05ab7d74617fe1fff056b87cdc2a6e1fd7061b832dc106e08b70beb82b9c166e09370f4385b9c194e168705c9a83442bea15552e6b854f43a4282d1696885c9471c215bb05dd854ac3e561dab0fd58796c15d61f090fc4bcb443c0a170506828775c17ae16250f7287b14e4e5f2d1f8689c0b49ba5d2d18bd18553471c215bb18f882eeb05a3f4d15468855343a9a1e3704568e38416da3e310add7d3462e4a1e050b82834143bae0bd71c70891fc138a0bbb0f7287cac3c4a3fc0d468fc3443c2237191c707c3462e4a4b3304eb743463ffe15c90ee48329b41a30bff0fffb3d443e6e0cb7051b8329c172616f5355f73d4617fe1fff63a887d9c19ce0a6705c985bd4f47dc75185ff8c94db6a2bb518ab087f7bb6a30b930ae685584187e22c8e5a8c7c243a922476f9a8c2ffc2ffe1fff05bf87dfc11fe0cff0be387f1c18ae0a570afb8287c2c3e0a5f0b2f876fc177e1d670e9b827242b2617ff3d1c82dd413ea0af50eefb8544127da95197488d8d392a317a3049585cac2a561f2b0b03ad143c2a3a6510fc2a054382a338e11a26605462f462821049585cac1556152b0f9585aac2c0e1fbb1c70ad143aca317a30e9287c4c64e9a6518aa685e8c69aa1fe317816e946789e09ad7e28669462f46085b06038301514a3152304f17c94617461f111629831d4539a0a0352287094616220b310f247f14610021f1116298c1cc539a51fd0640827f43fc20c58da28c278c5f1a358cca28c588c539aa4518471874b4623984518b92858e42e8a7a7aec28c20042e527cb706408565449e9885184008b3d41901b0518b9282ffc2ffe1fff0ed882215632216e50fb2833955322939105bf85dfc3efe08ff067f85f1c18ae0a570afb877dc143e161f052f8597c3b7e0bbf0eb3833242d921f091eef85ffd6a21939185ff87ffc3b920ac90f6487c9c114e0aa70b5385e9c3f4e086706338259c2ace0b670bb387d9c11ce0ce70f8387c247bbe16f5053385a85c301a9918bff87ffc110e1dc90fe36c64618020bff0bff87ffdcd220841062082c242e1208870fe38589c124e17272cf49fad4b37a0b931c599735bcd2308010bb882ffc2ffe1fff4d8883404160217010b7087b842bc209f10f838321c2b0e09470ba38571c2f8e082706138789c2a4e1d270f9c82e4c2bea5de70a9e874853e22154d7c488775498ce0cc6fc48c7b3419460ccd06638f5cc138e702d0b0a85b1ca95e17750ff98202c3f260c530f8585c2cf8ce58e6ef88c7eb412e99f11863e8e384198e15bb05dd85d342a561f2b065d8581c3ada54b30b5685b1cb1ce2dc12a5766c4617fe17ff0fffaff8416fe177f0fbf823fc19fe0c57052b857dc3bee0a1f0b0f8297c2cbe1dbf05df8759c9b6ade115a88c2dd413ea0af50eef824fc2d42fd00c288c796c2ab6152b0f95856ec3ff6be10d488c23ac15d6152b0f9582fec1776be10c888c2e6c2f36152b0595856ec2ff6be119c709840bbc2317ff500885ffd8022f6110ba6b5843ec23153d0ac99c70bac2317250bff820d4479a15930ec288ccc7bbe247f38e18e3842b761dbb05dd85eec2a560b2b0f95832ac173617db0aed8766c3faa46cb2a57824fde8220abf0fe1be043e82317ff341b8585521c21ed50f1785a5411061574fc08e40443c5e0a391a45941fc2ade4003056787b14caca16250f7264047108232a9203f680462d42c0118eef8564c18fa71c2dff0c5e8c17fe1fff4d7082f34145a162d0f16824b42f2e08570b7b827dc103e1f9f062f821fc18fe167f0abf875fc1812156705c9857d43e722653065d82aec2d761ebb0a9582cac3e560cab049582f6c2b76096b0fad878ec3ff60cfb62f085a849191c5e18b9287db56dc23f290aef8e38410860c437770832fc3e9a99210f1f8c12c1a06162f064e828e417fa0ccf2fa497fecdba9eee186009840dedc216c10be87db86f28e0a8cdb70c55343d9a0ccd0aef832fd324268370f1fa43846096162ecd70c30043eda0bff0fffacd8413ca17e50ff282054112e0a9704bb82bbc3dde085f0aaf8757c2ebe0cdf056f856043f020c6705c9857d43e721d217470855343d9a0ccd0f4fb2384173de8e1e7b0afd843d3dc8e1cc909a0dc2b3ec0e10417a4387af027cb525a78aacb81c3088317c9942f417b5bf618ba6b5e048d9654af4ba08567b9ec30c7d47b0c5e8c17aa0adb0b6d854ac3e5608eb060385aec11f60b6d0eb6983f4903654b304218224de6c30bf11f1f6cd862f460bff0fffa7c84108a09450aa2875141a2e1717053b879dc2dde0c1f0a8f8747c2e3e0c9f054f820243c120ce30fd39e6d4172615f57b3085535e2c216a10f66857bbe2c31ecd0666857bc3fded7813e5abb284969e9921341b8aacc17de1fcf0441b0985b2420842fb30f3185d2421fef0a95824ac19363f290af785a843e9a9921341b82fbd04c220490ec287a14115e086f613087f3cd23a29f4e130c220c2fb18261841a8256c16b60b2b0b5582cec1376be20e630eea843ffa1d2147d0854f43d06d86104578e3843b0a15bb130588123b0c31eb9063e8e3843b7a) (ReplayFast.packedGroup 6 0x17db05758576c2c0e1fbb0feabb425d9920b3f2f3387fcc10160a0b236587e4c18a609530bd2822943d4ab2c98bc9828cc2e660b3306198b5ac3be2163104d6829c584a24168f664c5c9417fec8c90f8282c14175e176f746482c6479020ae90be1879542d46df1105fc909a3d1931da911c99f3039193b549236585e8c5b021f6d0ab6854b5de920b1916e385e8dbe221e75186887c23de931f6d0bd1a9d243fda1d5d0f2a85a8c3cea0b131fe069d262eda1f6d05ff832742eba17ed71a485dbda6921ed51fe085a5419061e74e9a4c5db43d3abd48f1a4c5e8c3a4616a3121f831e44325bd4985ff854c4b44a170d0ba882ebc3b5235213e606d5262c96094b0ea587e4c2ca61d530be9878cc2aa673191bb4938ebd29317851294824ac2e56152b0f958796c19760aeb0b0382db43ada54b325fd87c243f129648f724c2db43ada54b34724c5e15b401f6498fc285b5b6c934abf3f0575926cfaa0c80cb24c7db42f461fff412485c743e3a1d4305a18339de492aa498527b292760a295317ae87c9263d46b2499f4182feba49315552f7e649263ffe1ea75828bac238493f5d10f6b6092618021f6d0fffaac25ae12e68904f285f943fca0815060a822742e8e089704bb82bbc10be155f066f856043f020c1d0f0e8319c173ec3890ea487eb42a92159f57c482a3d60a20c370ab087a7dbce2220b065d6be262ee21725053e825851ec20c370f4f9f1cc3a4216152f3387fcc10160a0b236587e4c18a609530bd287a942f260a330599830cc5ad61df0e1c4c5e8c3ada0cbb055d85aec3d7609bb0a9582cac3e560cab0b558306c19360bdb0ebd8301c17561efb0ffd829ac19f60b5b6f88a5a243dca9189053eb46271e820842c8c4c2a3d60a20c37041a876446a620d110aac82ac414b21ec54490827a42bb2082315e987a8b2d13a4890bd179a2618021f6d0bd187ffc106ad0890eb6832ec2d763d730a9587cac17920a290b148561c13ce15770bfb8583c123a16a7067b857ac193608db0f6d82f6c180e091b0feab12250912a4899fda8278b89130a7d28f4612262d6eb0510b6b855846a6215d90558876dc10ee314b484487ddba11396b11720642262e4a16b75828834142dae15610e9082ddc2eea16150ea687a5415aa3e573b7687fcbae130bff0fff8303c2ebe1f675d84a5ac45d05bb0985ff8213d5a12eb09e098bd74356130bff0fff85fd57be2d909060787d9d9a121d6d065d8ac242a561f370495a74264a52ad08f684c21f462a5ad0985ffae4239a1317a30ea4821b413c60bff0b0387cac48ee172b0f9b894a57213b0510427764263eda17a30fffad8242d4e3d73123f8b62c16da086d17208278c2a5616070bbd87cac177627351c709c91c10860c430fee889436c130c010b9287db42f4608355ff8877a560a2dff10eb68b62c19760abb0f5d826ed9de20bc90614828a42c521e290ac3859dc2fee09810b6b854ac16560cab0b55854f42bd60c9b042d8301c17561f1b0535833ec16b61d2104f18fed43dca0b490558857643b2208770edb834442ab20d05051c82a659c421f82dff8ebfc5bfe33db55bf867fc79de2f7f11eb96bfc63ada2d8b6778bdfc614fa16b6dbf8c30043eda17a30ea487eb410da2e410f728278c2a5616070ed587eac2ef61f2b39398764465520bbb191a855644e4e7e690514832737be30c010fb682ffc3ffe09e50bf287f94102a0c15044e85d1c112e097705778217c2abe175f066f856043f021e1d0633a1bc4151e0a7d6778875b43a923db5172087b942a561fab0bbd9f80c3b221559062173bc6197616bb0f5d854ac3e560cab060387fec19f6a0f0c378c5e8c3bd2b0517ae8855843d3ede71065d82aec2d761ebb04dd854ac16561f2b065585aac18360c9b05ed8301c1a0e1e3b0f3d85dac3ff60cfb05adb7c442b3e17750e90a83c42a7a88f10546875c45c8209e31fda8d4c311e317a317208278c7f6a8b71607887b9341e3cf410421703c63d2a08010bb6a15c43d660bb351b887e4c3aa617930fa98592c3e96160b0b6a952bc3c2a09150ec6856342fda463b0640828843b6a15dcc5b8c5c942e0a0d050557831bc2a46c700d1b8c5db43d660bb30fc98754c2d160b8b0b258582c3bea16d50f0a85fb46a6208310558825343c460c6ec2b8fc5c43d461693044687c0c16e2082f05588a7d418ddf1718bd182c4c2a461f831725831bc13d2165914fa87764105dde7185b6875b42a5a16ad0fc2a71c42a7a6dd51b648592c3a961f930ea987fcc2aa625cd7538adac42b3dea718f5aa89c42a920b71713882e7da4e316150ea69799bc4e3088d34ca689c62f461f090475854ac7c7e177b1b84671c76d62159f0bbab46c560e21f090475833ac2a560b2b0fd58796c2cf6177b045d85e8c14da39d11fda8224c3dcaa1310fc16c1c63f121d490436855243d2a1d210b9285db5e36217f51eda8b9043dca152b05a287eac16d6177b05fd89c9c80fe7e030ec882dc414d20aaf0aac82f842ca2088d1cd887e0c3d461ffd0611a16c43f261d330f5987fcc3c321619194087e943e52168915e0858cc3c660c530b298232c129615dd0bf6616c6100217930f8585a2c17160c81063a877d43b82094cf8d8cf02c2a56369ae8d8c5c942e0a0aaf5f58875242a923ab1203f6fac63e1208eb0a9587eac2c761d3b1e90877446415b6b18fd6b5ac748621f08cb58c54add241e6b185f8822242e4a1d210ab087a7d89621e050b8283414155e0c6f04e2af2c416da1d6d0ec4bf2c4747e3fe10ec87f2c7e962bcb1865d826ec2a5616ab060382d6d196333930f727d2c62f460b6d0eb6876242f5a309904f1712c63f0adf31065d82aec3d7609bb0a9582cac195616ab0603879ec14d60cfb05ad9e73c2f4609e317258324c645ddf31840085e8c3ffe0b6d0eb6854b4115a1d8905c482e7c2c2a3b190a958301ca96609e31d1f8567c97f617130449875342eea1e952f338556c10861f83040587cac2a7a16fd062987fec8f9e24110b698762c3d460c110461894832a63)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe19977cc8c94c2dea0a66f7ccc7ffda4920b77574c8299bef3379e97cb4b5e66757656e96ccc79e663eda17a32b74917a41086dc1912948268412561d2b0555854ac165616ab052d8796c2cf608bb05bd87eec76a62b690ff685a0ce2aa0c9305f88b5443dc9f5998fff8319c3ac21e9ecaccc59f51ec1e5998f848f1d41775c5998fb38772464a6bbc8dcccd7bcc4a51d9999294821841342092b0e9597bcc2a560b2b0b3d822ece725e1998fff8559ddd3215dec0ccc2ffc3ffe171f0fd3857bddd33325369246ba6664a66a18e74cc2ffc2ffe15930ec987dfbad330bff0bff87ffc3efe1d670eef827d4b905ba99840085db43d2a15315e4cb9f24f96a46cb2a5787854122a16154e0c85fb419021e2317b96f2662ee2176d05d18dda4194217210bc98214c14a61e530aa987e4c18a6165304a98754c2ba617d30ff982c2c3e6616b3057985e2c3c661fcb05b98262c3a967319480c859c45ee61df50f118588ce03217ed047185b443c2a172d0f7e832242d69a7198bb885db42ffe156f5924bb0642fea1e956e0cbb8646ed20ca10bc98214c14a61e530fc98314c2ca609530e99822cc2ee61ff30ae585e2c3c660b7304c59cc6419721df5448c877c562321e1511a8a78642b3a1e9d0ad7825442f71891984d6858c41899b1198b9285ffd3c3215af04a887d142b720bb90f54994ec13859e19fe0c85e8bdc3308010bb885db42f4617ff73e49f2d48d961e15048a952bc2fda9c19046e832042f260a5317b987e4c2ca616310be9878cce6321df10ab8825442b5efc198fe1a29442d45dc19b3748581b3833093151947b0662ffe0abf0b0aa5f2318330bff0fffb0fa43bfe0b57060785c7c2ebe167f057f87d9d5a121dc90ef4a0da440d617850ec9a80643a42e018c80cc58554ed1e019c00cb7fa34033ed091840894a300330bff0666b01a43d7ddfe98fb685e8c17fe87e90bb7ac9242b461da30e918548dcf921615618087afb0fd308010bb687a548d96153173e4952bc8c4a1e15048a85854cfaa24830640823745ee5c3e98fff82e4d2ed208a70b5387e9c18ce156705b38339dabd1f5e98fffac1443d4dd5e9d47482dd440d6e8e9053eb53a43a42f1e904a58752c2ca61d530f198554cc595f1e9dd748294c2ca61e33398c855c42ca266350fffb9f247e3e4b4f050a9bdf43cce1da7066687f0cc2060bfb0bfd854ac1656083b0f1d882a375d3cae910a987fcc3f260a33316572ba61002176d3165828cc2c661e330fc98314c2ca61ff30bc587a2d69d20c810aca82b543c2a16156fb485fb369d3091573e4753a62fa60c330fc98254c2f26168b05c58592c1416376978747a3a760a223aad474e0da43eca0ce53ddd7c3a61002176d0bba8854dcf921e15048a858542fda0c816fb4c77d412627c24f7b4c2ffc2ffe1fff0b7f85dfd2ed21766ebb4c5ffd5cd197698ee4857d506d1a7698bb885c942eda23510a98859c42ea21551045c877c4f27609ad0fe2823754f9193698bff87ffc16fe15f505b360da617fe17ff0fffb65a4144e09570bfb8547c2abe087f057f87bfc16fe0b670f9c82e4cd432b968fcb4cfa0c3f55b969d82885e3bb2d30bff0bffb99a4620216070f9585cadc2d2165f05c985d7bc2d317ff0fffb39a417261fc7052b877dc3ace25295734ec144171dce6985ff87ffc124e0b570607a74243ecde66985ff85ffc3ffe8a690eff85d7c2dfe1f7f0fb3ab4241672bbc8c534c5ffc3ffeefa958288763c111e17e70fc387a9c3f1e0a8f194882e3c149e16b7062785d35e0d21e850b878748410026123119585dd43d2a46cb73e4854c48d1a09d5048a91895ac91f0699eb987484c2461e8f40348263d80d3161573e4601a65b160ccd05b69c604115adff0f7d4c77a42e721f6d0bd187ffd7152eba90b8e87c743a860b430b938335c19cedba98bc2829f53051eba98fffa8ea43a8e17170f3b87bbc3f4e178571d4cae0c4091a3a98fb687ffd3b521d1d058e8589d66519da9860087db42f4617ff0fffacaa43fca0815046382a5c2cbe0c1d063385e1414fa174d6854a6aa5c3520cbb0f5d854ac19560c07067d88b43c35317a36f5485dec2a560bdb06038f603bd530c43042185c0c2f462841041a87eac3a76167b2a4e85e8c74aa213f1da961aa6c1c60b6d7ee08762461319aa98666b3bc548620b6d0eb6822b4b2f9b2a98bd185ffd29521df70bc2829f58912161b048d854ac3e560c070b5d823ec1086fdc10aa68f345a15194a98ba6b42a43d6a0a7d38e1874849379b8a98bff87ffc178e085704fb8317c177e1567236a8994ba1530c010fffbbca410820c4104438589c2e4e59bd0bc288ccbde531f6d0bd185ffc3ffe9c29759485c743e3a1d4305a18335c19fe0ce70adf85e14199af248f594c7db43ffe93290e8e82c7566531557350c85d9b26530a7d0bc2b0ca34653462533ea70ca62ffeb529054b8597c173e0ccd6778875b416da08ad5ef8a89c36a530c010bd185ffde2520a41052b82824172e2d8b06668f8fc1126171304218f0c44e69f1298bff87ffd825208ff0efb9730c3acdc129860087db5545208434314828a42c52091d28f4833dc2c360ccd0a95abfc59de2acc1472482db30c531fff350cae8a63cce0ccd38c082fc5b211aa298fff85dec11f6152b0f958301c123651e93cf48799c199a2d8b38c0821b4bdd19c298fff85fd42c2af4294be48599be853d4294be48565ba8531f6d0bd185e1414fae8290b8e87c743a860b434c14ec9242d45e8298bd185ffd6f921df70ffb947a42c361e1b048d854ac16561f2b060382cec18d616bb047d8210c13c608931e90855b36f936a190acfa5f263a42e7c9a3659799b4f9392010fb4823e30f933abb283e894a377930bff0fff857fc3c4e09270eab82d5c101e0c0f058f85c7c16be0a7f0b3f82bfc3ecebb0904b087cddd292154d0bc2820042ee2172505ff820d4199a1ecd0f5f87f7c2c2a1d211294821841342092b0e9585cac1556152b059587cac2d561dab0fd58586c3cb60cbb0b7d82fec19b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9905860087db43ffe0b93770285f943fca08c7054b87bbc18be0adf0633b78152b321e9eef02c25842e9a0c36f702c7ffd940a0b090b848221c2e4e59bd0fd5829ac2cd6152b065585aac2b760c070f5d82bec55c2fdc0e502c7ffd980a08a70fd38559c19ced249053385d34194e0b85053e8f5cc71ee36c9206382db3980b1f6d0bd1ac0143a860b430e9387d5c19ae0a0f044f8237c12fe1eff04b0832dc95fe1db1453487815e491b005ed7ca9be3a00b17ff0fff833fc3f8e165f0eb3825843a6ece990ba6b5a63dff317ff78fcadfe5aed2f7f9f9a882e3b6ff31fff65fc82e4db7f208c7054b87bbc18beb3f9063376fe63ffeca490f5387e1d53f1cbf985ff877fc2ebebb08d9fcc30043edaa9f904f285f94182a1747044b825dc15de085f0aaf8337c15be1581060e82a3d60a20c377358855843d3ede71065d854ac11d61f0974fcc7e151d71a9f9e5248293db5f2f6f8f8fcc300417fe17ff0fff87904170e1df706078783c2d4e16b705c9b6be560a20b770ab085b5bedf3ca490ec78223c2d1e17e75b2469be7a492819970cc87a5c16eeae98ed7cc555525f20845058b859dc103ed2f9652487c3ba5f387c97bcc64be7b9f20c970abb85bbc3f3e6a1965248323bb9f3b4f905c88279c1a2e1797350cb292417cdb4f9860087db512720bc90614828a42c521e290ac38779c3cee1ef704fb85fdc2c1e0981050e8247558f2154d6f3cbcde5b4f28eb957dcbbde42a56dc78f7bcc7cedeef20b6d0456af1e3eef31725041a82aec3d760b2b065587d6c3cf60cfb064ab2de42daeba790442a7fc396f339d118b0af1e3e6f3da790bd1a3ae532f21f090475833ac2dd6152b059585aac3f561e5b065d85dec15360b7b0483875b5d4421d917cbc87e0c11261682fcbcc5e8c2ab233c104f1665e63c2215c50eac85c6c3e36089b0a9582cac3d561f3b04ad82aec3ef6157b531c875b3bcf3fa796d3ca3ae548621f090f08857143ab2171b0f8d854ac16560c07055d952cbf4f3da794d3c6e9e72ed216d6ed3cc5d35ec919a79c75cb5ac5b8f2152b0603952cc15761ebb0595832ac3cf60cfb2f7485c0c4a7dbc798ea6833dbb8f31fab065d8d48416d9ac798b92a0ce42d6eb0510b6b874843f0a15cd475ca8ee54f720b6d0eb685eb47f821f2b0fcd827ec3ff68fb904db858e55f7208ad04c482e242cf217b7041185c143b46153d35b06bee63e126d03047563ee7ad6217a30ec482e2413c62cb90eac69ee619760abb0f5d854ac16560cab04758301c3e361e7b067d87c2527721e1114a964ee676a63a470bd168ee62e4a1f770bbab9ae41a0a1705043b85edd0b720cbb055d854ac165608eb0bcd87c24138a1ed10b3c616e62f46083505b6875b5dd72152b05cd8796c2eb60c955f5c9bac411263fc10f95830ec97f60bf55f586fae63d8a16790ee8b7883dd73085b0f9dadae414d98eb98fc482fc52c91b6b98bd182a4c2e260804f35ce3ce416da1d6d655c85dec19f6152b06558756c97f62e40e55cc5e8dc172153d3f409d03c7d7e1ff30b0587e4c3aa6164b05d98aacc3b6ea4b90fc18224c13c60c075660854ac2e36714f7490692e62f461e83685c8278d9442086d064d82a6c2a560b2b0f2d833ac97f61f08e85cc281c16563e6ef05cc210dfb820c070503ab3042a560b2b30718796c2cf608bb731c63ce62f460cbb0b5d87aec2a561f2b06558326c180e1ffb067dbace42a7ad188f59cc5e8ce81e3ebf0ff98582c3f261d530b2582ecc5566aa210edb60ce612c217250b6ba29a43c0a17a5045287a9414fac4890b0d8246c2a561f2b060385aec11f608437ee08333419eec939741c87ddb92733cd10bd1624e742720c8704a38571cd432ca490bc3684e75072ca49062785e3c156e158f0ec78223c2fced6390aa688b242e9ac248eb1cf68e43b62ba38f31cc2fc54c7317a31ce8829b42b8a33c0dd1cc98acb471da398b92b092514d21e050bd2822943d4a1f0505828f5cc48fe3ddf119982c3c2e1e806904c785855287245553a3587a3d01b2235132988dda3287317a30a9e8e38417761f2b0b0387484fb6a983998c987c23d0731d21406c6a0e61002176d0ef4bf7642f921fc904148579c14ee16f743e48eaed73321eb77cb4adf64f3d245e92b74a67641085b7d98b9282614150a0bb70fdb85d144a52092b0b95854ac3e56177b0b038310c108616fd0ffe8ada42b6e0c390be282e646ac216d8feecfd765dbb237890ba685b9bdbb3174d04b087f5c2a6e6a18faecee2a5f3b21717060f825843fae83690f02add63f3b3d9d90fcb9a863b3b3bad9350c66767adb21f6d12948268412561d2b0b95854ac16561f2b0b0d859ec143616071da98ada43fda095d058c9c5542bd20bf1536cb9e63adb308bb0595874ac4a51a6d98f848589410c209a124aa6eb661802085105288255c3d0217f10504b4b6412c216e6e96cc5c943b62d9690f0285e94114a1ea50f828585c14fa23331eb9ae365f1b2d4d93daa9aef3a9b3177b0fbd854ac16560c07059dbaf43f1b30ccd284d6e3662b2e1d21406c82e5c199aaff10fe1a4444c2061e7904bc87b142f5236831f1f60366100217710b0a9799c3fe6080b050587e4c18a6095359646dd66f3d2f96971d49bcd5af31a759860082ffc3ffe0841058485c24110e16270493aa644466659bcf9acc7db417fe17ff0fffb35643a3a16270b7f85dfc2ece0b930afab4925ded217dee6acc300417fe17ff0fffba565a4b21641052b82d5c114e0b930afab492518321e96f4acc300417fe17ff0fff8210418821de1058485c24110e1fc7049387fc42c12a9912cf482e4c3b221fab0435829ac2cd6152b0595832ac2d561f3b0add8301c3cf61ebb057d8ab85fb82710319689fdad2ed20ac6e92cc2ffc2ffe1fff7c2ca306416fe1f7f0efb8587c2cbe0bbf0eb38d54d88b20b75057a824fd75321785674ca9c6388b3d9690b729c70bf0b317ff0fffbc1643bee165f0eb3b5a65b8323100f82cc764c17fe1fff502c85d7d8b31a0598fffbd6650332) (ReplayFast.packedGroup 6 0x9d650f84aab943e561d2151726ab963eda083505dd87fec193a1da30b2e82f0c6815a2e5840085c943eda1fff0b4d85cec2d76097b047d825b42f0639210bfa8f3cd41ca1da3192785974111a16596a4082dc42a5608316fe88bdcc2fb2154106408569c2e2217c51de5683963eda0bfb0bfd854ac1656083b6a408a56c3c760bf50b2e879742ba21e8cebb2c30044e6a15a30f9582fec2ff6173b0b5d8581c2e0e152b0595821ed3aca1f091469b52045c82098304b68a56c72421ec104e082f0c16b99d6585f8b0593dacb1d2560b26b5963dca1e5b04ad8556c3ab6152b059587cac195615bb0603879ec3ff60cfb77528768c649e3934e4b2c28cc3c661f930b2987fcc14a6094b36ea8fafb82cb17710fff87485294a153d36ea874f42c961e4b04a58552c3a961f9306298594c12a61d530f5985dcc11a6178b0f1982dcc2aa6ffa50ed3b619548ca08890ef8bd69578caac650bd18f8d44e69bc658fffab19465ea152541526b1961846b5a4e632c7db411d60aeb0a9587cac5f1a0bbb195a691963e1208eb1278854adaca2353eec32c27143d8a1f09047582bac49e2152b0f958be342cf6177b05fd82eec76a63934ffd2c7db43d72e5a50a958796c17f615a30ed18308c1186c3a505a2b2e956b4a3241044487c2415d624f10f958248c5f1a553ae5d2c7ffc174e0cb90a919242c49e223ff0ae287c23874b17710bd187ffc3dca1f13127887c2411121df15ad2bd697854a0ba6dad2c7a54135a17310f26796962ee217a30fff823ac1336085b0add8301c3e120ab90444877c5754a0ba76c28a114447fe15c57752afa9471aa15a6df52c5c9414721669040c7ba963eda17a30f728cbd42ab61d5b0f95832ac3ff60cfb04f18248c44a23934dd52c5c942f46a2a50b328571447fe09e30b1c854a42a4608190534bec03454b1fff6152fb295054b15a70f8887a54a1161e691e727b296144a32f50f4a826b41846508b059887933294b17710bd187ffc5ffe34151f5f87fcc1016160b0fc98314c3aa61f530519855cc19e6168b05c58592c17961dd30fb98762c2e960bb315598569dec4a1da74f1287c24111215c50ef8a14942a56092b0add831ec180e38e1799282e9c144a8a51197a7cc96180217250bb687db510a21fc56c2885504122a161904a0829a43ad209210bf682a74193a0b03049e8308c3d2a09ad0b98884430a4b17250bb687ffc3cb61ee5051282e9d10a2d8510aa0824642c32dfd104d2875a42ca209d10bf687ee43d861e66cf12c23ac2a56177b05fd88a3449e1f6258f5c87b141172da250f84823ac2a561e5b0f728549449e1da258bb885e8c3ffe08890ef887a54135afc2505d3828943dca32f50f2d8548c5081fc258b9282e8d10a21fc50b9882454189a0af90efa8788d28a1d42585ff85ffc3ffe16ff0bbf857d42ecdf8258fb685e8c17fe17ff0fffadf142a3a1d1d058e85b8c3dc616270aab85bfc2efe176705c98d8842ef6152b04959a8643f1eb051141085cdb6f8b17ff0fffbd7142dca1f6554c8b8f1419fe0a570efb8587c2cbe0bbf0eb3bd314e3862853066485b25cb31e3c585ff87ffc3b920ac90f648229c2d4e1fa706338559c3ece0ce711ef7d7177a0af0c57a62aa315098a94c505c9a0715d38a1e770f77b2924111de9c58fffac715c38a0a976f628319b638b1fff0ef3b7b142d4de1c5e524a49242fcedec4c0e2c27dc18beca490ec777b161802dcc57b6287905b5f215614c627db1618021f6d4162827942fca0c150ba38225c12ee0aef042f8557c19be1581060e82a3c2ac21e9f616285735cd6226e16f3870b162b9ae9f8c162f6be4459209cd4c6277317698ac249582882a3db5f2b6494c627d317aed2f8c4da62c5add60a216d6ca62c300410820c41652487e1b098b0bff6c627e3162ffe1df77bfc76316181ecbf8cc62c2ddd9492168ed462c7db42e3a1f1d55247c31618021f6d05ff85ffc3ffe1de94122827943fca0815044e85d1c118e0897054b825dc15de1eef042f8317c2cbe175f066f82b7c183a0c6705c9b891412c21725061bb49642f4a08a50f5287c14160a0aaf0637829f43a421d610f4fae5142ef60cfb0a95832ac17b60c070f5dbb9242f460ccd05cfa03647b02159edca2c310c1086ee45475cb05143e12a14505cfa03642b3e86a91f18a4913428bcef112107051611d616eb0a9585aac197609077ee07b916199a0b9f406c8567c2e0608834922854ac3cb6167b7522ae9143d8a3b52dd22c5e8c3dca16251d2a7a9162f46083504e28278c2ffa1da90f0891593248b0c07649c789163c0a0b8579ac830db048b0c0105ff85ffc3ffec785042082b8416121709044382a1c3b0e15470fa38771c3f8e0a27049385c9c3fe216092cde82e4c3f56086b0535859ac2a560b2b065585aac3e7615bb0603879ec3d760afb157091d54e086fdc13fb582b1d4eb21e0505c2a29a43d0dc78585ff87ffd160abb05478287c9c114e0aa70b5385e9c3f4e086704b38559c16ce1f6704738339c3e0ed2490533a7c155d0a3e0f0fb685e8c12561d2b0b9582aac2a560b2b0f9585aac3cb60cbb0b3d85dec16f616070fdd8ab84a0fa5ef306218210c56d23b530ff685a0c11260c930ab687b9417123430d742c5c943ffe0ca7692c85e94114a1ea50f8282c1414fa1da705d387485550a1667406cae8a3550b0c01424285f0c2f52ec850a9591d543ef608fb059587cac2f3615ab048d87fed6909ec858600826ac2c360b9b05fdad216163216a30f10877e416c216c104bc61217510a152b0b3d85dec18867b551da96a2163eda15bb063d91d54193a08fb05748340c3a461f2b2966856ac12365e6905b067c163ffe1e0505c2a29a4194d8f058fb685e8c17fefb050f8e8750c16860cd76dd4877fbf60bb0055de46ec162ffe0cff0efb8587c177e355338e162c162ffe1fff18808581c3e56172b0ec98295c3bee25290eb36f41618020bff0fff85535dff2d005628287904170e0c0f0f0785a9c1726b004e282c2ffd320a1dff0baf8764d7791))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7d0add82eec2a561f2b065d8581d94ea4db57a62729d62f46c2755be282db412ca7eb50456885d413c5c2758fffa4da5186ae8e90ec188eac2bea08f56124a83443e4e0aa704338239c3e0e9dd4d23ac7ffdc46a1db159dabe09416ea9369461ab3ed414fa0c7d7a6288eac2bea25ab1035823d541a21f27055385e9c10ce08e70f83a0f543ccdcfb58bff87ffd2f6a1d6704b0bd3132f6b1fff0afa896ac40d616f5047a87c9c154e17a704338239c3e0e1e6771ea8299b676b1fff041c8759465227eb526da87ce412721d390b9c87c9c154e17a704338259c16ce08e70f838799c2b4e09a7449abd2d411eae0311067b1cd43f5a0c010b9287db42f461fff04f18301c140e16070a9582cac3e560cbb0b3d85dec17f6e9210eb585cac4e6a0b6d0ed1826241186324f0e908da2416e2dfd105c18299c2c4215410fee858543a9a15b15c2082de43b4e15290b8285d145a966dd50b258552c3f2609530bb982dcc7db5f4b58fff8599d2e6a0b750b7a8299c2c2ac8b4c25ac2dc5bfa21d210418855057d4a341133be722d62e4a1e950ea695b5446a21ff304058582c8f9e1f9306298754c114a1ea50bc985ecc3ce6164b053982ecc4b9aba50cb9ac833d8e6af361684471cd618021f6d0bd1820d410da1713044989cd42b461f2b05fd85fec100e0aeb0b5d825ec11f6152b059585aac3e120b6d05c1855ac1836099b042d8206c2f361f6b04c48c93c2ffa4fbb05b887fb4b7fa1621055c856c43dd2b6b8c49ac5c943ffe153d0ec18e38418fa20cf0add82eec14ce16ad0a9587cac2c2a0cbb0b0387534a9661d210b33934042eea54af0f4a822943d4a17050ff98202c789e1f93062987c2c17961dd30ec585d2de4a1e2358fffaf0d43e7217397af48329b786bf825461aad0d414faf4c57474b0923186b17ff2cf487f1b686b17250fffbff544b56206b0afa85bd43e4e0aa70bd38219c11ce1f0705338799c194ef5e90fa6877a5a4b217a50452bf753006bad6549f27ff562e4a17ff0fff823fc2f8e0c570afb8287c14be1dbf0eb3bd315ad320abf0e9b877a43e9ad2590f8282c142b5e156f59248568c3b4615230e91ae10327abc951129478f5792a23e0f11d5a0f563a9afc94feeac7a95d071bdd5c36ab594449e19dd58b9287ffda3aa0d050b8282e9c3b4e1dd1548887f0d0a22911154ea859943c4a1e7954a8827e416e1a9d58f72827143e12aa95055882dc3a3ab17a3416ab8b556daa09d16b288d8d42a560cbb05fd825b4111a09e30ed1b4a542c0db6d5cd6a854ac11d686d50456abd5412d986d58f84b59441292a95105b866b562f460b6b065d82dc412da09490456b6c05aca209e2f16ac5e8c3a920a931f1f60b5736aa0bf10456827455eaa096d1f1f830042f461713044989cd465ea1f2b0ae2825ec11f690d50a95858ec17f615a36fe88e384138217bb0546832ada32990d5841d856ec17ea38e10ad185e0c2ff6324f0595878ec2d19af55860087db4106a0cbb055d854ac1656083b0fad878ec17ea0a8d0b468270443119b55860085c942f461fff602abe15558aa152b05b585c6c14b61e5b0b1d82fec16e21ee50418874842c42dfd10aa082b043d8209c1672a876ec177617bb059587cac19560a1b054d82c1c15d61d1b0b03828ec3e1209e305fa82ac43d1a0ba70fe187715852a169306118248c13d2b254e72ac5c943eda17a30fff8e3843b4615a305e18308c193a1d230b1e8248c3fba0ba704f18281c16560a9b592ac7f642b4e17c50b3499df43df21f93057987acc18a629f50f259b75358ab0c01041d856ec17ea38e14d4ab520413820bc30f4693cbc3b45f8558b3688dcc18020b6b0b1d82dc42a92dfd10f848270415d60a8d0f95830ec17e9c055860087db42f461fff0b28857443ba21da748ca859b45c82152b0f2d85d6c2c760bfb0f7282d15b32a08c305e1b165471c20c9d64a88568c2eba163d04a085c4c3fba15c104f1b8a54140e1fb90595874842ee61f73054d87e4c18a61fd90bc98592c13667bfd0ad371656177626a10f95821b45b61d995841a8768c71c21dbd0bdd8325419560c8d68cac28ec17e99195c0ca825b41976152b4d4a606561802088d4d4a854ac17f61da31c70876ec17761fbb059587cac2d561deb05758581c15561f0904a0832c446a59a9584758a56c3e11aa9585b5aa5442a5615bb60a8b5203a52b1f2b05dd8e383c52b08011a0c85db3852b09830f81aec03f92b15cd64b285c942f461fff0fc2be4542a7a38e10ac182af42b761dbb05dd854ac16561f2b0f2d832ec17f60a1b054d82c1c15d61607698a859956c2a1f090fc48c9043a4234151f5f87fcc1016160b0fc98314c3aa6164b0ba982ecd8e2a0d051fa982e9b8e2b0c010bd187ffc556615a704f1821b45ea6096d12bb8588467e21fd8e98ac5c943ffe1ee5568a87c242c4a09250e9082e9c2b4e0d051f2b6b4562e4a1fff05f88ee4c3d46c165068285c14174e1da70f12ae103f22bc9515cf2893c552a2c61505f8ad85527cac165060085c943ffe0d050b8282e9c3b4e1ed105b88588413f217f904a08568c3d8256b50bfd6d8562e4a1fff04e2a75942e0a1da6e30ac30043eda1fff0f84b0f952fca16657a0a82e9c15620b7162f285b0412821e21660a854ac3cd60bfb0fe88568c3b461d2313508c2d3982b099b042d8d71be82b17a305bc8d0d42e4a1f6d0bd187ffc2b461da306118278c180e0a070a9582cac2cf6177b054d857ec16461e950bae858f43fba17831927859643bb215a70be2874847cae508b0f9885c44779597e5860087ffc3a4293e50b128249412920ba70ad382dc47cae16c10e9e825042b821e95284564f962f461ee514208796b87cb17250fff834142e0a0ba70ed382ac42c4a0b7162f287b9465ea155b0e9187cad7082249ae2f2c21e414f27c074d286e7962e4a1fff6632abb94174e15230f1289cd465ea15a30f95b5d9417f60beb0b82854ac3b4e09c56c3282ac47321aee58b9285e8c1a0aed6556b2b5d9418460923058985c4c3d2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x329126dabbb343bd2b0512b9382ffde15a0ce505728ca449b6aeecd0ef4ac145b41a2a0af856fe8b5f04a0b756a12a30d5fa5a1e050fb282395dd9a154d5796af8b5e989af2d8bffb68b43bd20b856d96823fc2f8e0c570afb8287c14be1dbf79ac874dbb65b0bff12d5a2cb5b41ae8cd0f9b62cb63ffeda2d0f9382a9c2f4e0867047387c1de6b20ca6fe96c5c9417fe17ff0fffb68b58c5ade2d0f9382a9c2f4e086704b38759c3ece08e70f83a4f3440d6d3cd0b7a8553414cefe2d0ef485734194ef3590bd2822943d4a0ccd741c8799bfc5bfa2d5f16fa3a55799de2dfd16b18b56c5af4c549e6b6835d79ad3ccdb16f68b5f45ac62d0ef482645d459c62d8bffb183414adfa2d8bffb2f343bedda2d8bffa853419fdea2d8b9285e8c2ffeedcd674cbbb342a9a1d210eb0825844a52092b0b95854ac3e561e5b05758581c4092ffcd49b4b683415ea08ff0be38315c2bee0a1f052f876fc177e1ddf0e9b824fde6b21f050582856bc2ade98390bd1bb7342c4a309304f17ff362e4a0bff0bff857fc3c4e1d57040782c7c16be0a7f0fbf87cdc3fbef3591035833342f4a08a50f52a03643d7debcdd684aaf362b9ac248e5e6c2ffc3ffe0c0f6d0685a9ba79b1d93776664f363ffeedcd0b7287d9419ca1dc97c1285d9c3cdacdccf6e6c5ffd519a165ee6e6c2ffc3ffea9cd50a687725a1a20ac90f6485a9c3f4e15670fb3ba3a43e120a7d4f666a73617fe17ff0fff87dfc19fe1df70b0f82efc3acef4c5066485b243e1235534f66f319449e1eecd85ff85ffdb59a177f0fbf833fc14ae1df70b0f8597c177e4db57a6285e159419dacd85ffba8358c1aa14d5466ac3343c0a17657c12b50944b56fccd6d06859fdd999fccd8fffbf834194e36e774747b33617feda0d1929857fc3c4e1d5704078303c163e171f05af82bfdd19a1f3705c2ae934109de8cd8bc2ab423519b0bff0fff85d7db41a0c66d866c2ffc3ffeff4d0b5387e9c2ace17675f267fd3617feda0d0aff8789c3aae080f060782c7c2e3e0b5f053f859fc15fe16ff69a687cdd5a121de9059c894a43ac20aab0fef85aac3f76ed096f2674d362e4a0bff04b0855845042084f0fef824ac2e56c64d068285c142a561f2b05d285dbc175e1e5b0e9d832ec15d616075dc6ad1343d7e17750b0abc535f71a09c546587c53617fe15390f1c8273d916a152ed0a6c2ffc3ffe1dff6d068339b7c9bca0d0fb3779376cea17250fb682ffc3e0a0b0505d785dbd64921da30ad185f0cf479c64d85ff877a576a2ba4d8aaab91342a7a6dd50ec98592c3a961f850fc98754c3fe6155312e68a08417fe092b0b95854ac3e560cbb0b03ad135a4e2dff50f5f6d13617fe206b2a5982cfbc89b0bff6ec682ebc2b0a1d9305ffaee343d7e1d210f508a08412561d2b0b95854ac16561f2b05b58796c3a760cbb0eb582bac2c0e1d4d7dc682fc43da209c505b8856c467261ee50a9c85644a9667e80fdc6e58343e11bb8d8ee887f0c50421f6d0495822ac2a560cab0b1d829ec17f60a3b3081b1c0417ba1e7d062e882a3bb1b1d930fc2aea343f4228210495874ac2e5608ab0a9582cac3e560cab0bad858ec3bd60b0705758581c14760bf558c6a06343e11b18d841a82744115a168d054682f0c1929818d8fb685e8c106afa8d04a4875c42a9209e36ffaa5a343d1a0c5d064a65a363eda172305e185a4c3bbab300fd46ccd4c2f45ba8d85ff87afc2c2ab90d7c1282dd440d60cf5584685dbc3a9a23510ff98582c8f9e1f930ea988ffc2f26164b05d9897345566152f05128a08412561d2b0b95854ac16561f2b0f2d877ac15d616070f72857143e120ab111a96c23616f2830d11ff874843d4228210495874ac2e56152b059587cac16d61e5b0e9d832ec3ad61deb045d82bac2c0e0bff0ea68f95c2a5ef30d0f848249446a639210aa4825b3e61b0bf10ae2856c43dca0b710a928262470a5830d8b92858e42a52f50d12e682a842f261f930f5998483ea1b080123e78ccfc4b96a10d0b34832043fc208d119586e43617fe08390a9c8273c8f9e1d4d708688d44df0252410e9096b03c21b1d4d1a686843616ea206b0aca85b53fc1b0bff0fff85a9c3f4e0c670ab385d9c3ece0ce705c987e159419960d8bd18e4845482096ce306c2ffc3ffe0b570453b68363e7215f57c127a836fd6a59e97c127283748ead6756f3ab8834fd6a59e953ac788363ffe82f5041c825943aca32910f9c824e43a7217390f9382a9c2f4e086704b382d9c11ce1f070ad38269debd20ca70bd1b7fd523eae7f504f1822b413a2bbf50b7aabd5412da1713139a87cac2f5609eb621877fd62f46092b0b95854ac3e560bfb0b038768c13c60bc31ac679fd62f4691f504f1b6fd42deabbf5e39a8833bb7ebebf549fa87c23d7eb17a3047582bac2a561f2b6afa85c4c4e6993f58600821b5abea152b041db520417ea0bc30ed185fec52b60b2b0b60822543c761e8ceafac5c943ffe0b6b065d82fec12da61030ad18768c111a1da706118548c2e0a152905d385f15096991f58b9285db43eda1fff06038581c120e152b0f9585aac16d60bfb05dd89cd42dd661030ed18308c3b4e0bc30e908da242e0a15290ba28327414ce175d0e9182e9c2f8a7a7b425a9b7542fda09fd36a360bd62e4a1fff7c12a4da42bea25ab047a85bd43e4e0aa70bd38219c11ce1f070533b25451aeaef75401aa9195aca216250ea482e9c6c6a152b065d82fec12da61030ed18769c111a09055eea8329c2e9ac3e8f7bac7ffc2ccaed751f078329c2e4a17a30fffaa5d42e9a1da761f487f0db0ca6103058282fec2ff60ba70a9582cac180e0d071720b520410f609e317a98a56c2f520983044a82d73daeb23ab7474a775584918d758b9287ffc17e208ad68baa85d5006a09c50ed3aa5d44756e8e90b82a0b558491a9758b9287ffc3bd23e0f7b3a8329ba2eb17a304f18f8fdb601a1758bd187c4c152627351230825b3bceb17ff0fff87f1c3ace4db549eabd313eceb1f055b3ac5d35e6b1d675853e8e3843b7a) (ReplayFast.packedGroup 0 0x1fff78568339415ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 4] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩, ⟨(m.upC 25 1 [29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 18, 58] (by decide)), ⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.upC 38 0 [46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [43, 46, 58] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 42] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩, ⟨(m.upC 60 0 [62, 56] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 52] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 0 1 (by decide)), (m.bitC 2 0 3 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 2 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 2 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 3 (by decide)), (m.bitC 26 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩, ⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩, ⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 1 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 5 1 2 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 2 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩, ⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 5 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 43 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 45 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 53 1 5 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.bitC 62 1 2 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 44 1 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 25 0 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b68 : f 68 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 137, 142, 155, 193, 214, 249, 252] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 137 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 249 ||| 2 ^ 252).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h252 : (2 ^ 252 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h87, h120, h137, h142, h155, h193, h214, h249, h252]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : assign p 68 = true := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : assign p 126 = false := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b43 b60 b68 b71 b77 b96 b107 b124 b126
