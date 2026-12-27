import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 79724190736521)) (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 114908697059465)))) (.fork (.fork (leaf 97316510998665) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346057))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 59927477723179)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 33538661720085)))) (.fork (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715))) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 48933703852103) (.fork (leaf 44535120453641) (leaf 48933703852101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 48933166948361)) (.fork (leaf 57730333810761) (.fork (leaf 48933703852041) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 51132727140421) (.fork (leaf 44535388872717) (leaf 59929625501773)))))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849485) (.fork (leaf 121509793800333) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405532717255))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 48933972254741)))))) (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323878914215296663700) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 142662397276985583665217688) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345490653)) (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216701431968) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16846315739) (leaf 16846250203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4260199))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4473267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4456895) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4538831))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 11677687854) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 13690953804) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 136353133035596) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe4f694258838e81d2e0efa078b21e300f1d3bfa09188fff27afa118409220719074b03aed1d7e0ec69dfd0f7b279422cbc1e1c0e5707ff93d2d0e300eaa03af21d801d8e4f4d455d82cfc0ecc8caa02754d22875722f6a67243ffc9e644f46460f13bf83fcc3ffc0fd8cf06279d13d011fb53aa209d44e7c47df23bad167e4e381ffd05a102d013cd01f740fbe08de4c8ea36503ffa77f43ffc0be007d203fe01fe109d44e3c675403eed167f17869e0a0fdb279221e2a75343c3808028fff278b210481d54075e43b003b1c9e120749675403ab99a421cda1ffe4f0807f781fe41f3e07d0278483b991d0ecea807ff92cf910f61f7211fd3bf61cae0fde9dfd0faa9dfd0fff043f01c600e38072e472f8399809d539f20802891a67522142014fc0f0e276821048092c076003b0812311fac04ea271e22f680bd805e90ddba3ab90ecc86a246a32351d0d48ca824288828980cb40cb7065d032fc10cc0e9f43a7219a419d60d0f0342019b81adc0cbe2327048d436d9258e1cae4ec807ed93b251d0c0fde02754e6e87ff8e8787ff93a989d820fef0275138f19a009b421fb64ebe43eb4ea7a757a2ddd18d68abb25412b8c11aee86bc070f13a9d0c22061207fb90c5809d538f29d560fba07df013aa725d3aa11fee04ea9d1104ea9c9b04ea9ce30fe702754e8d827503c381fb44e3c536821d681fb64e8d07ed010059c78ce9542080399c17b539f61ffe4e9103fd01f4274843f7a73e42f681ffe4b690fb90fff072d83ae80fe28feb9cf90c6a47ff817c40be40be7039801d800f840b7a05bf939b47f7d2da4727d39c51cb40eb703c403e6c1f3c0fe607f5138f117b44e3a1f6f078603f7039581fb5393e8d940ffa432c01d1109604e6242c283f1d17b43b4f42d7449d85ed021bc1436060c5da7a355d0d588d5a459781968196e0cba032c819f019dc099a44cdafdf4840f1f1a9c988f9705ed4e3c83ac81f309c7a87da47cb9268198460b2f059d816809c8005ec0eed4e3e268c8fdf86554d0487cb8395c9c6e1d06998c8caa9ba10caa9a330401448d23ffc1fac4dd44653032a80a681b6c46b5a35b90cb40cba067581a381a76065c06a3937ed082404610495812580e300e9703af21d840ec80766425813855165e0b3f1da7ccbda70303ab9950288661fb68f6243784099a44cda1d3951d80e9f474d321a013af2e0a396a1bc2242c2266913368e9a45830161490d009d71d068eafa6f8a1e18769e8b2f127aa3f7d1cac075903df03f5e446c3ffc9bc407f803fd01cb81d760f1603e801fc40fb88ff66664b378d165f33328fdd2da656c00e5605bbb37690b980ebf07ddb2dd47fdc1d649bacccbd459f8fdfa5b6a1f5a65f41d640eb40fdb07ebcdcd87dbb346d9a33331a9b524d68428401e1849ea84b0072b136b0997ac6ca2671a2cbc0f9807be07efa19601fbc47b6450d814289b68845c26daa462a69bcab026d9536bc9b604d8742c28edea181cd4482d711cdd769a1eca1576050e050dccf58583039589adc850803c3093d509600b1a02c6135c98d944ce3459781f309b3087c426a18f7787efa196016ee8c6b66c4a22e88f92861205c7017288f8686bc050d835dc51ea3bae9b0a0a1b07759350c76f41f8516ee8c6b47eb0a5749690cc63429c8275c0c240c2705c7017288f86850a035e03dad1b5e0dc68c8b0fd603ec31b2452bb31521ffe4d576365134911e2c8b1a0f034d6603c34d5a820023ffc101e0722039281cb91cbe4d536365134648e40cd210e350759269203f6c9a4a0759078701ef849ea84b003e603f781cac0f97269b01e18991ccc7e269423f7d0cb04d3c26a081f851fac295d9a4d2e69269ba3f5811fc28f5852746f042c281f855cd228f502d74737820023f5815764d2842590259812ce04b403c82ac2c167e4cfa64e92219957ed32f9165f33a68d9331ea0b1493d61f2e46ca03ad4d1f82d0021ee541493d51fb64d1922954d0587f59340c7dbc3ffc143c4d0c472d01e201f3c07f147f303fac1f6ec9a1459d9267c3f343f680f0c24f542f603958996c8b2f07ef4cbea46907ea872d03adc1efd33e21ffe0fd60513014441eacc66b1ecf0abb059fcb6987ff83ae897e61fc616ee8fdf432c02cfc99d48b9b1c3023bad95048e1e481f273683e64c2387ff9338515764ce343af2ebe839b493d5865f323a1cac07590787132f50eb407cc07ed83f7d18d68fff2666231f80ff48658059f92a09996c0eeb451389cd98ff2e182998c4c23265b03ffc99868a271dcd0fff03f8b308c7f743f7d1ffe4b6965b582cfc77341f324d0c3ffc0fb88f8f07dd83edc1d5c0fbe990d0fd61a44132ac49ea8fde264722aec9958cc8f03e649a083e34c9e87ff8316c994287b903e0a1f101cf4cc8e5da782cfe59bc3ffc993a87fa664d4c93a64d9324527ac93d509600736074703a3d0e7c4c8e455dcc2387efa3f787d528b3f991d499f3ef54c8507dd83dd81f6e0e4e073f212c098fcfaa698fd268275f44330071710cc81d0c4c7e2340bea9859781f698d42bb4f0e8907be07eb03f7d9194065814a711a2098ce88fe08fa11a0498d847c6450dc7f18284014441fac44ab234b07b2a35b1318c1ffe42948e6f0a27262e81d05396a476a2106487482850143098b2aac00e83074143d92b71d1afc10380f5307cc03ac83f58976e30a803ad130050cb00fdb0200a24691fac4c2644430221c0888092e04978399c1c9ecbdc459f92a09246a08660717b26c809600a1b23b5108308ff08e3e4e0801444144c08be4390238fd1b1ec914435e0235c1bd6071214f3872aa61123fac1f6e8b3f93430b774635a3f5898044b3724b4b2d010c220612061303ef910cc4be0491a83a395c608d77450d81af01bec0e1e1141218c50a220a26056783dad1eb6c91444670235c165c1fa6165f2da297f20e4f07dd83ef81f6e0fbf64d0b2d8635c43f7d97a84bdc25f8a3f9c1fd6077242d049a1a5f7a2cbe5b042ddd18d6cb3725f022fa817d605c602e481dd112be4be102c412d05953d2cce10f61d1692d2ca824775a21ec74742469125e07310733838d90b404a81443d8e2f850f12d841cae0b774635b2cdc1fbc49a142fa02fa80bec0c7f03a2a12c016344bbf254f12d2913ae0f47536cc76a84330b8c10d7c8d7e23b5108301e8e9c1053810fd60653032a814cc0534029b06db11ad68d6e46b7a19681974065e0675833dc0d280d5706a3833d81a4e4b9b03b3039a81f7ecb6d45978b9d991a47e7212348fd625c0212580ec20764075722cfc95048866039b212c010f6074964e891da87b12099b44cd2fdb41d348e9f64340b6100e9c85291fb9874c87eb12dd41c9e4b6d45978168436f6859e2342a12c00b14d5ee12348b3f25b6a24bc0e620e6725412b5723fc52cdc96732366157605a223fc4a82a5b032d55769e4b6107efa2cfc1436d2da143d2d361fac4b5725ad31b2885f8850e5dcb0776573b2168246743f58556e6dee1fac4b4f459d82cfc0e80cb4b1d1f0fd6155b8e7e87eb10c64fc24287a18cc93d51fb61ae025a031b280f7c0fdf47ef019623e5c1d149342ca821f7d0fff03fc01fe80fe24a810fb90fe707f5c9a187ff81f051f0c07c49387077462f003f5890384ab742a00275c09d8430807a3a1e6517ee4ad507fdb2c5d179e0bd60ddba18d10d448614032d0355c0d720c1a4a3e228ec169e323a1fac3f631faba6eb088dc0d574356235690cb40cb7065d019e419f60692034b035ac0cf80d2a035d033b895e4850c028501eb11ed4903846bf01c0816ec8b4f02bc015b04a26288b6446215240afc6cb21fac476a64be92b68934e07ac6573a15b184a80f6a64c290388200231a91fac0ae742ba220b80818898602120265d59e89ee646433f6282002297c0a6409af42653d4587eb0316c0bd8050e175312abd7eae9bac23b5235f81aae86ac46ad21c080cb40cb7065d02dd90cf20cfb034901a581ad60d2a067702d3c16ce497d12b72fd242b64b40118b605ec028712abd1afc4aa925538f478304036781bbe0e0f048bb2a7c48b41b241b4c77a275acc99d233e235f81ed48d8f46cf0415972e42f7a233c142014f60538254901dd1144e051007efa3da9903805ec24cec8d887eb120704db24a8507fda1444144c0f6a43d632064246a48170ddbca8387eb017b0857923621fbc0fff24d8129d10a280721072301d481df40f6e03e0329d48dc4fde209601cf20fdc0fff2531a1708170c0e5e039801d800f840fef6533232a8890a84b00e890ffa432c118f1fba43ffc1fac49d746530329c0ca80caa0298029980a680a6b029b06db11ad686b646b721968196e0cba0334833ac19ee0681069d835780d08065c06a3929090e440e4707531270c3e0c93d593f84a1703c312874943e1bb7072b03f7d0800848c651321188118c08c7038c91f2d5d020511051301d211d3c8e9b52e82120113fea77f138e861c8200a24699110888616ae1269808c038be0e4c3f741f5d053e025803a3d5ce88d7e0717b0b1823081c601d2e0eaa03b33284109601cda376e4a0a428882898144e3f700e9349b84e2b8f07c4db2282f074d2266d1334bf6d074fb21a00e9c85290ef7874c853f829ec93b449f0423081c601d5449b84ddb8f07c1d3489d70e6d49ed43930fdac7d7410051234c9e544430221c1cd4c9a6022f0e2fa366926bd09d849e003acc9a082002123110fe044103942727c71dc38e81d2e3f6b0f2149c002750395c1cac24f543ad49cfa40e09b664165270c9388078607cb92599938e865822428765a3e5a142091b711e6096126be0ea20efb03dc49a184e7839580eb4075903c3093d51cae0f979343091a47ff824ac0ebcc4a14e548766858d038be4d7c16224d4c39bc1cf60e2e073581d180e8926861ffe05891d0f050c7e870d8f4364a1af01afc07128fd90fd703df496987eb017b22c6c10011fac42bc5faba13080a480d574356235690cb40cb7065d019e419f606920351035ac1a2e0d2a06770f06093008997420a3d4486bf01c0816ec8b6705a7bf4987eb015e00ad925ca0800848c47eb01050111c040c424a296d0084c0a4e167a0997820023f5815ce882e020630bec084c0a9f42ea0997a46c925990b10960e920688fe24af07da8240223b811de049452bfc651850d9255091ee8541029f012c061628d7e173a09b3e33fc21988cfa0fd62484a316c0cb047f84288828989262493a1f54af0a81cee8e765ea6b20641afc12350382921509228a6dc039d2235c8fd61d021fac1bb746a3a32e80cdc123503f0a1ec9902e1ea609188c6a47eb115681cee8e76640c816b8246a0740446b92451376e85e903512351d0cb40cba033481a041a1e0d6e0240312a911dc0c36024a231ed146eb9920800848c47eb11ca87a26b14f033b233bd196e065e0341460987efa17b07d528741571826abd369d1ad891f407da647f2b9203b8512148c5c0fdf62410ede856d923b591ec44857eed48f1435f235f81c4e101191df2e30139b0e6e97240f0a873741db91cfcc8dd07dfa1960144e47c742760ab004f484308246f22f3c903ec84b90913b658d970c5b02f646b885e792331ea6c32aa46542ddd18d68bea02fb03d1d61561d161fac1b6c63dc319b46b743a3d17b4ecb25ca20d7e8daf0fd60653014d036d88d6b46b72196819740ceb0347034ec0cb80d47244683fec1ffc0faf245403a3d09601bb72459921607dfc2c68915647255e9ca219810f607765417bf71853d9225510cd223a160c0c162452212c0747cfaa51d1ec893244a9225d78540fbf42c281f91742c3cf803bb2f07c3d2d1bd07a723efe13ae1bc20f4b0866056303efd911c8a7b7a7326d978350fdb9111091a4364836982080117a1fbc1bb72433b21c84db23c1f14178fdb41336899a5474921a090e81c10073f21cf81cee8e7663fd277cd749c12c0381b1f2623e825cc14170266d1334bc1f1474921a03820467d8f93448108010400642db1ad8396a25cc14170266d13349bc2147491f25890270421ffe46b6059d3ea987eb072d41334a82e8f35052402611178c20743ed24537233ad146c065a8f7d0d7e03810389ce0c4100512348c6b435f0367851ea0917448b320c49070045e44a702178104c88de03241b61848d231ad0d908d7b06ff01920127c2d9a0802a238041f90c017b62113a1fac0511051303a7d0e9cc8170ddb8fdc17b120cee4db6032e81ab51ef60c68c47e147ac30887eb032f93760a5760cdca870508d06a246a32351d0d48865a065b832e8197e0669066f833ac1a7606840337032f80800848c47ff83f585cfec64e0240223b811de0494420622cdd0b520a377a1f10708f9327801aef0e5723faa196127ac93d50f7c0741458d47efa3b510830e08412c1388c1444144cfdc25cdab9d28fc2853e08382c2c50da88d7e036101c147af0c6cc4995040145bbab9444ea2baea06bf0ebad1bbe06f9037e01c140e0086bc0378837ac15b43f3102b4210b80ab4082642c7472ba392a1fb80f0c0f97027503dec0f980f0e8f8106080707038792a651ed878721d061fac7c6a1fac0c1b4307217e00bf4a3821fac0534647b0abb23a191eb81cac47af43a0a1629d9051cde39e51cb08f320fda072b01dc110de075905ed03f580e828a1b2365aff0836d88d6b5ec48196819d6068e04cd31d884cdc21980e828e5602c50f5d51afc06be037c81bf00e0a0e1f239e23f581fb4476103a402f680b1c3aea1d75a1c011c0c8e07435e01b000d8406d10378837ac0d940dd602d703b7915b4295d1d7a01da58ed4850c028501da91dac86211d9b043650a849b17867d0fd6215e26db11ad68d6e432d032e819d70c6e802b12e21fac3aea1d75b1b110e008e0645e781af00d8006d10378837ac0d9405ae056d0ebd00fc2a95d07eb01d640f428a1b215e26db11ad68d6e432d032e819d60d47783f0b0602c28f5d51afc06be239a91cec17b4faa60ac4473861bc42a6a39b06f6c3b8416b83f0c39780e508e2e45ed0e85875f4871a42cc816b8394c23fa362d11ec5cf4343d0d12865a065d01965e9dd1c511e1c0fdf638e03e5e38ec1001081246ca1c9d46ca0fb50abb238c2a1c88a6ef5d60e828b1a171824f99ebac3c380f0c46ec237791bf91edc07d103ea039ed1f5c8f8e465502f5c09d4470414a08eda859b03f588d2ec69842c28ecbc3e451bd9195446ca0727039f909d4050e08de46cb839a11bc8747c2c180b0b0a9e237842b57d5342fa7d530a8607c7b1b287d7c2aec8dbe46d5237091b918dc4871a571d0e2e83bb2b8e8747c32aa242c39ed5c743b6a11fc0fdf4655039588daa46cf473da2c69e9cc377c0e0af52608028b77454702a3c0e7ca87236b322af02f64483856dc64187152889a17d3d47855dc6c3866f2fd8d197e06b836d90b3e88c70b2f88e50c5b05eb81e180fdc0fda235c8246918d68b4e235c24f5a23c074183ed31ad10960095f1cdd07be027511aa00e340eeb071b01dd00e9246a945978ebe873747f5df54c395c0eb40fde072b01f308d408b2f1d7d0741878703f6c7d5287416196a40458598a9291c4f45280f290b365c6f449b63478a17d39228a96054b90be5fc3ca1600c1c8c1b42fc02ee82154bf8737c50c6a469dac29434f439f90e808e6e42ccb4b087ff919f43f6493d588f284b00e830401445fa11818ce688aa0368a20990d78083f63e50401448d222fd08c0845604551aff865d0197136cc6edd0bd206a246a32351d0d48865a065b832e8197e066906758343c0d08066e06b7032f8246a1b6c136c91938090088ef0477095fc20f08996451b813f8537410010918846a023401031092884c40e49a13c84cb410050a0c8505421884c8a31b118ec8c72865822f7214fa23fc1c880f7118ba8bde0fae039a462e877d81e208c6445ef0f21065822f7311bd0a7cfd9a8c1607be2312a14200a1c4627432c460e9157a257d77ed17ac8c328a7b029f117b88bde0fee2237ab9a41afc0ddf22b38e8fa307117bc1fdc07766237a257c1afc3d9b06cf0377c8bb03a3e35c02e7446bf446f850d81efa2ffc335c090088ef04770103109288976051b829b913f427ae8bd645f1429f0c2c51afc06be06ef81c141c3e26e4172c22f3c1fbe8caa8bb545ee07efa32aa2f24246918d68b4e7afd0ca602a0819608bc80fee175822f3e23cc17b22ed4343d78481a260bd83fee1aeea49c048b2245d8614854086270fd707cbc5d798f4456783c30123118d48fd622dea145014540a2b039081d400ea4077e07b7917218ab41cf28b8a0ed744afc484850f1120d095804ea05372bf010b5c059a0f7945ac439281d501d5607b907d303eac8b600edb450f013a88b1a05ae1f2d08fe04af813a80a1d14f20a1c4592439901d881d8e0f1e07c38966d0d6486b446b5219680cbc0cbf032c8336819de066c22c99120d12be0eea42750bca00b5c1fa28ab41d1a0f7c04ea0787115940eb516160b343d621aca810014db23cff1a391156420643958890684ac029d014f80960095f1858a35f80dc8070502d7115cd1d7c1ab54773a3f390b34ec961cd60e6e43a030c600b34073a5eb10d6545abca6d91d890f8b873bce7742022f48e10cc4561438c11568717515790ec0455a0e89075a22ad039ac0b5d15460960c3de7ab4895b04ad048d565920cda49cd819688e8410018a8484ac02580257c0e808e6e42cd0d1c87ac435950483a12110818846965933ea95734914b45c600e6e42cd07409f54b14b18a6887c9575a235f81bbe0e0f7b23453107838b922241cb9a48a5a85ae18ed0785939b4483876f216b9369c1f690b401dc2157644f843c3010011ffe44bd454302a1c0a880724075381e001f360f9f43e9010051cf6c3314583016140f90c4d7076d228788984886602b2a6a200d209ae1079da197879f086b4053b029f82022b497462fa389d113408970623018901afc0f5f435f0e88c41343ffc89e6878c03e910cc83fc4100118d48fff225f22a18150e054405c381c901d4e078007cd83e7d0b8044d44583039ed0b0a07c8626b83b6989a08a1e226122fd810cc0c7b4dc90565a269ae85963f8a3d6897712f20b0a07c85d09ba16876d228785c6e8b0602c2816100f90c4c2443301595353c1a8803472b96c60bce7746ec03eb91a989e2583c30ed3c3a0c7f50200431a90d1c9b0c1a3f0d6b435b235b90cb40cb7065d033ac19d40d4704cda266937824477131d42568549048c446b848d4090088ee0477812514afe0a3713df0401448d21190122e1d261f9c85991dcf040044cda26695058282e600a813104f9a06a246a3210310cb40cb7041b81a381a34056442acad1fc1dbc8599091ac05b82f6014387ecafaa60cb0ba06097404b94dcd447c5ce906be4e0ba35f9858c30fc10762cba7f00faa617af0c6a080088570263015910ba8171218ce863454449bdb9858aeb18687a1a290cb4065e0351035ac1ab6ba8e08028ad642b521089255c2c781cac07be07ed90e087d62441945ed111640f0d0dfa144e27a454fc11149170c0ebe156144118200310950964096604b383be81e1e0f1b0403839bd0b180f0655b721584887e850c028501de987523bde6afa2b6052e28a7c819d68676467730e940cb40cb7065d0245d0d240d6b0332034a81a7e0d5a04670239836d8077a52f1a306d0c1c8a3749550400620d0162810dc086a039e01d081cd6040c54ae816b873fc16283a341e1886fc8a2713d22162817b43ea943a34410975d8c6a82d710fc4122c89174475811c008e408e6218021af01c3c255245af01658188c258612bba325c0c542585217d219500a60074402002123187a888c70832a3a794b1c14060c100d9b4367236791b3e86d061d821af01af60d7e036001b081b5406f80715837dc0e10071102c710e185c64c37645af8773c22b80bdf619f211c886008a6e0c100916448ba23ac08e00472047310c010d780e0e070f0954916bc05960623096180c68a57745efa18a8173e2585217d214c08774073c876507aa47b32f44d19d6865a068381a88451e140a36d8bd891cef0d9b436821af00d840704038901c45446c92890c54103846bf2e32848d2366d0d9c86d0435e035ec0d8406d1037c01c100e240e2b06c701c440930858e0ee78976d871c847221800d4ac3c2b093e16ee8c6b619f09768173c86404314816e0dc8416d816d6437221ba891783c310df514fc0a2705ed432ea1bba40451c4e8d7e035f0a3d43a0d0da83a0c6aa848d436791afc05b84ea3091a4238011c811cc04984368a1af01b2ca0fa51ea8877021c835dd1af486be46bfa1b050d780d7b06bf01b000d840d9b06fb038781b56071606d30389c4ea286fa0383022dc1174058e21a702f6a196c246916ee8c6b619da1214867c0b9e52c330ccc16bc288912c1219010b700c6744a7915c85bba30fc4b822cba1234ba0b42380126116bc05b8128b229bc4abd0cac48d4ebe83a2c143933f4ebe873d4ebe874741d05769ec32a864908f635530fdb219301e4455801dda1e1c2ac03faf0f0e218f03f6c85f48caa215d8776828708abd1ff70aee1a8e6f0a166cecb20b34f5921954059a778b0bcf02f6018c47ff424691aee86be435e035f81b1e0da6045faf9cc230435dd2178bb8612348711514021b080da088e65d0207da42c2c2ad8200a24691aee06d14ec71ade3f350b1e6275075985d30bbb05dd026690ac88ceb433b233b90a94065a065b832e80d440d6b068b83568527e183a849c0f7b03f7031a90fb4c2c242f882f9817ce0b7a05bf86ad51dcebf8706aba1ab11ab4865a065b832e80cb2067c0695072d47656099b616381d11859486581f58a5baa16406f95da4d019c3a242c180b0a074447e3afae5c2dc3f5884b642b3462d81dc185761d0678a2fd5e856a8a7b02c50b71d1afc42504b7527b518f5a5baa149a2c180b0a42ab453d81dc10fc2b85b0e83077061532289c1d1eb7330fc929415d7107419a3fa355d1ab4865a065d019d00d440cee1417026691336c01504c721711155e0a960ac90b1e0b39426d453d90a2c381690b80e56a72d4786b0a06850090b80e5a8f1447eae428103a0a13b00b14385b1e571bac514b42780e5a909dd13ae1c0d42c50e16c84183cfe7b507042396a1c1061060a29c1cfea92005870a3c8133684b87b3d425e426e042e0396a07705e288fd5c84c28a270747a1f917b52dcce4b8a074153cea7c383a0a16284f6af4860a801011432c03f7d0b31095678a24a824f6afd4e180e0c1b46abafd386ad43679e184113845dc1fb88424a6d9443781965196c865c465f239f91f6c0fba03dd01968196e0cba065f833ac1a5e0d570359019f80cf40d6e0352108841f7e8658210ea6ed9160c422e4583c1a38635231ad1ffe05865e0c0305d180c0c7b5e54019041e5484ec0fd5293182cd01f657d724219079f2f3b552ba8b0682050fff0ddb308500b0cbeed7e130b0702d707d8a10781f69166c3f7e18b6065807bdc20a85fb8f0d4307503fd160c0fda840b1be542763f7ea0d5216640b0a055e055f907ec0fc287415c39016b83d04f0981fac334920e3a2e7c51528cba033d01a241adc41d504cd233ad0cec865a065b9043c0d4c07b245bba144483c6a7300dde41e2a0ed269685bba9cc05d62c1d245cf235f8178e0e1f18cf41c256e3a9c8d1afc061421b304c1026101f8516eea7301758a2e791afc07b242888315821b29bdb5d9b28e1a0df2ec600e829bdb4e58bad7934b21f811e5684ec75af099a4675a33b97f0e865a065d018040cf20cfb06a701ac01ad60689060ba1781821e0c4f45278776d249029ba1f6c41a042de10411130e099a5f9501f615cd405ae0fb341661fc3817111336899a4351235191a8e865a065b832e80cd20d0f034a034bc1aae0666033f019b80cf40d26091a904110800b6d148510130876300418020d025d8106e28ec07952133809008f4f451f905bd0c12048c473f213b036a03b2f02a121f61148e0b0764970c6a47ff8648d182e8c0704df015b014dcbf0a0b0d0b9f20ae0266d12ee0f4f45130f5351afc10d94310c0b48200231a91ffe0ceb433b233b919de865a065b832e80cbc06590332833680cf20cfb0351035ac0cf806a6035d01a240d300d5a066b848d482088e7e608781ec10a22412a44c3010310978412f060ba3018180e09be063da161914dc8a9e06438baa82fc017e40fb08f2a42763b2fa093a2fbc0bf27c6618d48fff060ba2ff8180c0c07063da16190c822e2e4dc5835f821b286141fb10ee201e5484ce0e57a13b039c404524fd501284f72431a90984052405373041818f69e4646030492060bc40e81476721e1e7c8e7e44eb87ea863d702d281160fb607dd102cc5fc240cc545383ca981d88ceb467721968197406a206b5835682156060e605d0e7e82002266d1334a82c0d59025bc0ba4097703d8210310c1ca8ec07a7a261808540d5746ad228fc1e7c865a065d027580a520cda066b05fa40a84923502402233813ee86214dad0c6a5fc381711133486a246a3a196819740d0f06ab819b80c1c8c1b491a839f98174947c44df3d4a879f2f3b513ae0bf707952a7ec5cd41f660b78409a060da8e041aae8d5a5e130f0d40cb40cba079f23ca90d440cee04eb0266d1334a82f1fa781ec11cfca8ec07a7a14a4147ea77a1776060104cd233ad19dc865a065d033680d440d5a091a8a3810c1c85fa1e768e7e82cc901a14e30408347eb048d550b6bfbf19b5048c46352bf8480e2123542d2016940b4c0c6e031c81d097aeca8a70797a13b0765e07e2454b3d7b866d219b93920865a065d033ac1a8e099a601385c487ed405f82002ec7c233e8798441b8106009d83b2f47fb400d04cda26691fac04004635300545fc240226013817110d448d4646a3a1968196e0cba0334833981a1e0d1603470355c19d40d1a06ab035b80c1cc03802b22215c8056840c42aca10680c040480463da13f9ea54100118d488370206215416da2042a1a3f82fdc0c088480425f21939724c100110ae05594603898e8200217480ba804bc0dee2e3582002a17c1836a31c06abaf0980cb406740351026390b88885702ea0564820022eec177e04c611c088c700ac8883708190ceb433b233b919de8678432d032dc1974065e065f833680ce20cfe068701a300d4406aa06b5819c01a2e068906ad0335c0d22060e460da3f587af810ab1ff72ff4dfefc100109188c6a5fc3a18110ba2064e064d8159114dc8559421482158090084a6280304004635216f017740bff14702a4fd0ac88645041b029b9219c14a208008c6a5fdeafe5513be05bc026282ee813b428e0549fa79a90ac886450322020d8083224ea0cb2a3814e37a1968177651660800848c46352a1187b12285f5fc6233ad0cec8cee4677a19e10cb40cb7065d01978197e068c035101aa80ce00d1703448356819ae0691114a042ac0c1cbf9542de02ee851c0a93f42b2219140c880836020c84338d86c31a97f0e860442e8819380c98285542b2223bc2acc266d133484c50262095fc3d4c33ad19dc865a065d01a881ab41ab50b890abb1fb2bf769d8f87988200228980a220f57563807b483e2a1961fba4432c1fbe85887ed70a3f088fae939fb6a8ec941789b640f4c899b5fa7899a9ea6ab9441afc0ddf0382bd0e86bf2e74862d813a9fadcf6c06354123118d4852e05270293c0928ae2f18f70fda03f701d644f72fd460c1c905f02fc017e92d8c1d017d6239ba0b103f3f0e8326e80801065a065d033ec0d440cee7d8304004de12301c78303c381e19840c825c028d8132eae803c792e5116e3a35f81bbe3f361f9b89b4d7d80fae20b5cfc827d8485ae07eb01f851ef6fc7e08028b77455302a9c173c8826422c21188675a33b90cb40cba033c833ec0d440d6b06ad0f060e64cfae03b84eba87a6689d70e58a1e8517ee3c281e130fbb4182ebefe06030fc017950065a136c8f07d19ee099a5b68a26edd8e419185754f07d196c865c465b832e80cfc06b1033d035b9f7a419640d44f07e19d68cef432d019780cf20cfb035101ac01ad606b41e0c0305d21288c06030084ae40c50317a18d484c202920a118246a3ed24675a19d919dc865a065b832e80cb20679067d81a881ad606ba034489b6478300a6e460ba301818f6b1f1028f1c458f42226694db288ff032ca32d91976865a065b819781a1e06840340029b94db684f013b508fe4da7302d505d2eb15734835f81bbe3d23453d8efb5369c1501496cb9445b8ebc0046bf029ec1bbe1faa7a670a7e0808a1c491c4e8e2a435e035f80d84aae67b648ca6053b029e814fc05400808a19600e248e264713a38a90d780d7b06bf01b081b1e0d9b06ef038381b560dc7035f01c140da83e2045830fa2d0e7cbb4f7b233e87474b039ad7c0a9ed609d4091a5f3921df80f120f1a078f01ce10f22bb4f03c12d1e80ef2bde50230222fd0a1c3de34d8322459127684be4f6e88661f320f99c7cd60e8f43a13e549da78b8c01f7e8fb67cc307465da78b8c03ef41d11769e2e301f753e545da78b8c051ea07ba03b72143868f8b5951eb10f3fc7a2e3e360f610401439e0f8f81cdca736073f29a590b0a050e1aca8ec4c1cecbe43041321078202085b135b90401448d210b010b43d8309150a1e0d440d6547ac4073a5e7f8f45c1ceebe2e491aa33693920865a067581ac87b2a266a16eebd6d0483ab57918be86304475833ad188c065a0507a35ac131e266676070c6a5f032307c0c200c76063b81d881e3c0fab03ff218b90d64865a066d01d19769e3b4703ef2b8c07b8e0b1a0fbc83ba90f48923502743d6d83acbe028735aed3c5c601d5a1fac0fda02750f7047bf4873e5da78a1c9ec8cf7890e7087915da781e091634347a03bca42e0216a1dc41ef28143855883d62187f8bb9463f60ecf43c2a7f5877b421ec0a1c3bc51d9f3dd244330f76d5c6027360747af7087374f75d76580e8f4287299b87dfa39f951ea076e5157bd829ee3223f85cb229dc1ee5aed3c7b8ef6f21d1e8e7643a02286989d42c698b64f7104f6a39ba7b8427b51d1f0a1e7b05077e07b781cf1769e347b0f75078203b723efd49fa2e5914ee01ec11e9e87d94284b13a9ea38741835e06c6866d233795052065a065f8355c0d708912161c1f920cb2865c465f28e250cb40cba065f8355c1adc06a45d450c6b473bac79c73b424691aee9c214ab8a1af0095096b20c608c5f45d382ef82e24100516ee8608054702a3c171e0b961a3e8f8f86b5a35b90cb40cba067581971eb2c237cd7d4d6543c043d621720b0ff9739a9cc136e4bb2c60dc17e020a2a56a0c1d0705070fa752946385c4837481c0816ec891a4635ab8b1225686513c0706b2435a235a90cb4065e065f8196419debbbe1a8ea0ba195430a85dcb0669433627acc0cb40cbf06b5018c13d587a52091884844483a11a408ec0494466d219680d641499062fa17110bb848ca12348da60381289183228a6e856b2f4582b54ed3c1e1cf50e0972231559e9075903f701f307a0e8a7b03ed22c687854f4e60d440cee505d24cc4fd5035f80d7c0ddf1e918100512348c6b51c1a16d816d6064042d9012610da286bc03630363c08c088bf504e305f8200aeda9bc4c246918d6a38342db02dac0f4288ae0320222fd0b6441627624a0be08028b7742ad271f84cd2266d098804c54aff04461275040145bbad1f94db8055a055b09cf056b4ed9409d43c345e80a3ed92a72b72e79ecbcf70fb506a246a3a1968197406690675819b987fcdd49cf5c2c69388cf2d50ca80a661e78af1603dd4f2d879d43c5c44ebbc39879f21f6113aeecc609b83c58048d231ad6910076e4a9b0b71d4fbc3ae253d2035f809d807d946cf01bb81c3e385b07952245d122c87d844670841011d604984368a1b491b4e86d4435e035ec0d8006c2037f01c000dec0e1706f3838a816ec8ada0d8922d9916ce343d032409a515dc42586044f02ae82c04f1607dd431a97872853c04eb813b079568c7a07dd26ad5764aed8679348b06171d87da832ca1971197c9bf0432d032e8197e052e05270137819ee066e06b701a90e1f4123118d4bc8a4515028ac145c091e048f831bc0c7407ba43ce23c9976c2bc260d902fa69e2b8f17121703c581e2da3ca911fc1bac1452a54d85b8e8d574356235694f48385b13ef035f80cb40cb7065d01f650fb08d9e0349034a8198c0cee05fb8245d0ad82104048d212610da286bc037f01c0016ec8b4f05b322dac0ae48641140b215393d04f16079f4f1601e54afc80edd0b1a5c773c3b1e230f12d180e10b8060da355d1ab4865a065d01a8819dc6f0a1e7c8769458d0d2485fc43cfe787a8b1a0e4e89cc976c28d7e175886ed869283cfe1e7c9bb60edd08fe1db087da961987da820021090109c2bea514ea3ba785a1f6a0800882e020a0aeb9d750ebad3d0aa77216340fd61e14aaafd71843dede0f434bd78481a621aae8d5a432d032e80cb206a2067709b64de14f06519540ffa1a440f0003bb4f0407efc31a917ee05fa02fc0133818f685c444c39ddb9e0626ad5764a3c001dcf35951df4015e0557e2dc75a32035f81b3c0ddf1dfe0f0005e1c3b7a525c853904eb8efb5de143ffc764a26d904cda266977e60586030721749493434bd0d30865a065d0336819acc3fe5cd22eb146bf036781bbec56e15b63ba65de40ef85525c853904ebbbc2955f8ef35764a3bda0dd107ea863d61f9618d68c2f030b07cb0182e8bf70e0687ea847068b6b079721e853f5a19020ed29c0b045707dc13f5822fe09b83bc403b82738cd444a4b90a7204014635aaafc5b8e8d7e06cf01b600dd80ddf038702459122ea75718f0097f563c6881a046f0108849fa9d140368a13200d781e62437f0315d0c7c2d9a0c6086b246b32359d0d688d6a585421968196e0cba032f032fc19b40679067d81a881ad6067c035301ae81ab40cef03360c3fc76d689d703d0a6f0977103b7e395b0c6a45fb8305d180c1094463da9c8d09740a3b056f09af82002aafc5b8e8d7e06cf01bb01bbe091653ab897f5104e1d0602062265d08480b4f167a27b990a5c97925c741dc20b620aee044b8462c5dd015a61436050e028501431daf42c685be4271176a13b5803bb23efd0f5c87b6443dbb4a82c50ed514e222ac00edd3b5056f901ec176943d3e5c761dba157607ee7659118a5758a225d2c6cb72081c49714765a9ab62022865803892389d1c5487fe435e035f80d840a1e050d0366c0d7c06d4077523d6974e2b9660a54091a5d750ebad16be44e20b182e693d43058c044db78982c53ae287ed3b198200214480a200f5743da2ec104cdc355d1ab4865a065d01965a45cab01d714ec70233e8a5e37c704b91927214c44cdcebe927ac261c130c05c45ac085478351472d5d84c33ad19de865a032f01ad00c608c5f431281890f4a4e83d19de9e8f432f030b8e884b1c04cd431a919d68cee432d032e80d440d5a0f4007bb42e2412c00b143ad01d698395869601f860802891a4457022f916be083a024c22099085cddee3e2231ae12348712471521af00d840700036a0c7a85bb424690b4225c5116fa6c19209ea6ce46bf0253c0d7c272109311faa63d7091a436483698f6341cb00fc4858555870401448d22b6c742885081d56a1044082404640232811981256049603b081d9018d6850e050d814280ecc8749474fa19600b42048a46cda1b410d7806c206e301c480e22258b02d806dd9276c1ef812348b774635aea490b980b9a063f81cc475323a98432c014301436050a03d621dd11ed485a1177590389d4b814387fdc196075280a1b0ee905a11c32a8f585bba31ad75088b9b02e7031f81cce3a85432c0ea1c14363bae0b42385f4505050e1ffd3a6e432c01958195e3a7e42870faf8200a246918d6ba6f03202389d1afc06be1d39a2218110ed25e7426a2af547aa14383c8c14387f746b807448850c0287014280802891a5d28a207c082008860443811100e408e3f47352168474108c6b4276028fc117c8d8f436521af00d8007120375016c0d734e89816eeba471d2421720172e0ef643c8a6d183be48351c2dc10e410ee0b774635a1820746085c805cb83bd90f22877c42d08bac51afc0e0f070f82f7c0c688c67461f018a80c80ba1f0e250401441321af95cd28d7e04870db290a7208b602d89afd87d7a1685d0d4286c3b84100510b43a1d547b1afd835e01c019ccc100510b4085b141f040145bba2a3c0a90de026e162e696e690e56742305401cd49011872b81d69cf647c746d2ce5a60e98889b74150a27091508ae1d0108be975a235f80dd80e1f1cfe011791b1e86ca435e01b000e240e063c4b39f146bd81c043c4a85ae03892df780d7806f403848df5c577c37a80e1437d70577a16b9bef413a9cf54d5b99ccc3f5c1ef6392b4653029d80a800658032b032bc739a88661ceaa1d45af4c24690e248e2a4d4a21af00d840d8f036a338f9cd48e68c204039cf1aca03fed9a843afc1d8c404618d6b9561cdca3a580ea20754075f83b180c8087124713a1af01afc0d8f035f0c91951ea07485a62816b83ac4e68c731e07be07ef02ddd18d6b9a90808a2e6817d40beb19232363d0d7806d106f5b95b8389238a90d7806c206c781b51b9dc100512348b774635a2a3c0a9007b907d381f580c808e264715235ec0d8406f6036a016c40b720498422b0aff848d231ad730c07c607ff03fec67fe8640444b913f83df0e5ac72da05ba07ef0100512348c6b42d8816b80b72396f18a30190109308e26422b035ec692e8dab044b8255d10b4d27e0ee8b22e1f9f0401440db4029cb403c3947acdd4431842ddd18d68d7a435f235ec1afc06f606d30389c1fbc064045f502fac123485b102dc8126108ac16061d6c078907bf81f380fe407f4081021fd90e248e264713a38a90d780d7b06bf01b081b1e0dab035f01b501234a7b55c9c2a3d40b6c0771424c2d40d113408ae692f0401448d29ed551ea07715a81a22b8117c8897044d020990930885a12af0fd61c3b2219870ee38ff43a883bf80f7239010437821a8396a876c432ca32d90cb88cbe432d032dc19740cbf067581a941aae0666033f035b80d481b6c1aca81f19144e374544eb813b01e748f27485c215806b84b5bc02d70f7a82c20a5d5c7e4100516eeb86c71f51cb554cc38f685bbae36117340ebf71e50cbe51c0a32fc0c006eb610d41cb5432ca32d90cb88cbe42d701968196e0cba065f83f3d19d606a506ab819980cfc0d6e035206db0695c373344eb813b01e8eb5c50f33040145bba18200eb238a044b5812d81e3e05c805cb8bac55d160d7e07078387c10de1cb545ef83b3d0cb28cb6432e232f90cb40cb7065d032fc0d4a0d4f06b701a9036d8359503c8ace65628c0a270703218d118ce86c0030a031180d94373b5c33813b00ef28eef485c22af80ac0272302e224250130e1782712eb733453d821bc396a8eeb5c2f8e1811954d6565cd2057819ccadccd14f6385b0437821b810d41cb55c17a72b50cb28cb6432e232f92bc2865a065b832e8197e0560067581a941aae0666033f035b80d481b6c02d70d70c76fcd60db22cdde40eb2385443df387184eba49a906a0100516eeb8651c3422a3c0a900fa703eb37808787386684ebb3a69c3237349750891a853d8e17c70c00fdb70b722821ffd0e1e435e035dc51eaba321234ae6918a30462951ea089a13ef049883df0de206ed0381a429b06db11ad68d6e435c2196819740cbf0334833ac0cb80cde1c212b5783ba4e0b00b5c383d4775ac8f43f4cb9a4673287004380a1af01af606d906db8b578705e84dc02680de8136d472b60ed29c0b1ba91ea18200a2ddd12d4096e078f83b3d0f22aeb1591e8241d0908a9a806bf01e15119c0ef64371028999dfcdf510a720a7b04eb83c380802891a5bed01dd01dd61c0b43bb2b9a45d62b14619ccaba6c1afc07004703236681c3e06bc0360038580e240e2b03650dfa86fb28897044d01168104c849849f2ad10808f805b60475816091dacb43d02610149018ce9c03062305028200a31ad116c05b002d889dc00c8093e548e2821684964862a11f7040145bba20f84b842aae69b6df561234b53e08bd10af08c890d982d734ab87ed810056f8a8f1f040d810385d62b14619cca35f81c0c86c5036001b28087cdcee6e66b7c04775a16b866761fa608008401448d2b9a4628c3399574d81c010e028e065ba901af01af606c0036c838581b6e06ca02680de280ed285ae076fade5c6f408ceb432d01964081885b104238da6c24c42669133690a204c3825bc4afe358103b52c9203b441005104e0a9a0413222a8117cb6e4444d8a2a50ed08cba0db503569b5cc16b99cd46a5c2304100516ee8a8f02a403e9c0fac0edb5ac1844281234b146174d8126108ac05b615ff040145bba32a86b2a374703df0dda06ece8a8f02a401d501f4e07d6040f03b6d368e89d768b935830ee10f0e1bb0a275c09d8075902d7372a9badb7338380238190d7806c00365352f82d701d640ee09a88191701fa40f408fcf19cca22b9aa3ca20c0c300c2e0f9607c3d3d1e0c17432d0266d0d507d8211fc07be6e7b29bf5ba0a373d207ca3d6537e8dcf4374aa79437543f6c0b5cdcea28a2246a6e5a370e03e603f785cd20f0e147a82469648ca38342d88363d0b6c44de13ae04ec03ac8a58d0b0837255b5a8da9c3d04da5818be863043f2a100118d4861603d0a3cb93e581b6a063da311c149e0c9a02e2295a56da2865a020102a680d1c10aa0acb370c072b33b28787369c9b650c9194f6a0d8f436421b290d780d7b036001b440db20dda06f581c101c560d8606db81b980dd4353f048d22ddd18d68b6f02d8016c46a840640424c2134014b413e548e2876fd121e048605cf2225c6cd6150a0802891a4304022f9112e089a1a4fa126110b4042e02db04f950b04852a052d0303d1dac8bb702611aa6820021a890d48865a065f833ac197c46721234a8f54487035dd0d7c86bc06bf0363c1b4c0e271a9f0246918d688be444d0126140fc6bf6097435bc44cda77a8353410010a980c2f031821ac90d68865a032f01a8819de069019df0266937b8159651528cba06ad035b825720630435921ad10cb4065e03511bc39b4c0770822b02099112e22fa0f980fde6d1f0400435921ad16c98065a032f0cf482064246916ee8c6b5b348c9194f6a365846c7a1b2109b806bc06bd81b440db20deb0382038ac1b0c0db703730d4fc09a0364f02d8016c40c808498452d04fcd3b7e91c5048781218112e0b9e505da468435c8291a12348c6b547aa21dc087206be46bf036981c4e364f02d8016c40c8090d2424c2296808b2d5e6648ca7b506c7a1af00da20dda06f5838ac6a7ed9361234b35618d735420f4306b2435a219680cbc06a206778d2602e2421981cac35fd462d8168442a28774076d83bac0ee40ecf03a401d240ed80771076b8d6116bf0361c4e05a72b5396a886a032ca32d90cb88cbe485c21968196e0cba065f816100ac00ceb03528355c0ccc067e06b701a91ae1c88dd0af027b519232363d0d781cb54437021a80da20dda06f5838ac0cb28cb6432e232f96a7a065a065b832e8197e0769467581a941aae0666033f035b80d4835c42bc30f7b1afba32a80eca07f611fb9b6c83ac8d7cd0fe435941ff735f043c48d6503c8cd7b50fe835941ffd35ea43e70d6507d7cd79d1efe35940f8d35e443ae0d6503b34d6580fec0fee03bb22cf80fd4b5dc1a5807e48e5aa21a80cb28cb6432e232f90cb40cb7065d032fc19d606a506ab819980cfc0d6e03520d2b86b6e89d7027601e950f34909242b00d6f00b88909404c38305d277689a63d090c6a42fc89c8d182e861a23c30c6a511ba9ed4648c84d106c7a1af00da20dda06f5838ac6a7e359e42fc8153009740c1745d52265d17fc061a0260831ed69460c060f4b0c6a4635a16c06a84064043d2a325c21286d8e1facd6526b1ed6466b24b58f396b1cb5465f24e94dd741965197c865a065f8355c0d6406a4062fa18c13d0005d026b934b01dbd08fe07bdb57e8200212e4097441560f0cd5ee13ae1e240ef10fda072b35328200a20991af48d7b06ed81bd80e2c357048e28aba85b7815d857fc22b86ad686bc6a990401448d2363c117c8897044d0226c693e842e042d8d55d1c4c87144715235ec0d8006c206dd81b680da8ce3218d68b6f02d8015d80c808aff4296030381bde84e643610dbe8368837681bd607120715b54287032ce0d0d800897036508be848d231ad16dec9561234845620e3091a4635a22b816de05b002d88190109308a5a08e2846949f9c1fb8696c35290fb508bf42302225c113404014fec891a9a8122d1c1d6c075c03c483dfc0f9c07f203fa01fd91954086f1a6301f896a0689d702d7022b864c28897044d0226c168c8401448d237e91bf686bc06bf035dc0da206d906dd07cbd104c849844cf8216d9c546ac03d143f6c69f4b4fc1a7c21e000f70d3a21d2c075169d1079103e334e886550d3c523e89d0709d28d3350b0a7186698c07e1591703f5c0eb40fde03e603c380f7cd36210de34c603f0a1d641f2e34dc07efac8b81fae075a07ef01f31a6c432a87efc10010804082768c30caa0d440d334374404015908816b8695a87a0442386a31930c1965274a065a096ea1ac80c6085bc26e70adb6763040042462205808c408c603b2a9df04ef68669433627acc0cb40cbf0351035a88dc4316c0b3c075907eb03e5c695ed2860b0aaade10de1f6a0b08ba520800b3d3081909d7027601f95647a07a147972467d3ebecb8a0db20dba4b5b349c1a4f07da8d51040199218cec43f042b6c0fb487e5591eb33b8263099a82a00404553b622fa160e2e2b05838a57450ea8d5746ad2196819740cda066b033b987fc14d836d88d6b46b721968197406690675819716af42c1d43ac2cfd39042f782b446a2079f4b8c13dac100516ee8e265489a35ec12d604b606dda8f7846b051cc68d406304617818580b889f2c28c906a246a3a1968197406690337146287ff833b93548780a1576345b4db6235ad678835ba115ccebe0800848c46352d05513ae04ec1a280cec41e568f3f59e7b432856d8cf3c68708c5b1a22816b80800848c463521e5968641e82668a334419251c0d8200a10c8085c13e5444d045e85bba31ad0c1005e119d3a4b29a0b0100109188c6a43cd21e9509721be10db50266d39200ceb433b219e1246a065a065b832fc2fde8907467d81a300cf806910467820bc106c102702b2a125118f6855944a30261c814c6a203d0ccf4d14ec0658032b032bc676487be0200a246918d687cc1a0122218110e092f03988399c117ca9db0c810fdb07eb81d699f4c100512348c6b43c883ff866a086404389238991c4e8e2a435e035ec1afc06c206c7836ac0d7c06d40413222a810b4cf561e1c0fde0200a246918d68640590881c491c4c8e2a53daa20990d780d7b0361022a810b40d8f06d581b50117c889a35f50fdb679106a2067781a419df416106712a85b54ba815990af2057a532d33b7491aa33690cdc865a065d033ac0d1c0d47677d062113ed04004d590266d133485c4441b82efc2b2c246918d68b4e03df0cec00fc2858556490adb674333995758aba6c66c88d7e057fa36680b6c23ea193e303e115c09c7445f229bc113479361fbc3397426e016b86736335367090c5b199d87e5848d278ac839cce500b5c33530f4133920cce8fdf862d8cd140b5c1f96117e8460445392a784cf8126114ae271e0800858413bc8a5d43cec2b3a66fccd520802870059b221af010b4427e641805ae03d02c985088a089b19ac81e590c608c5f425c840f119d68676467721968196e0cba033c81a880cf80d5f06ad026783d001e9c1877091a4380238190d7806c0036881b28117c889a024c2295c9f2c100128e6841a3d3705b605b5901382d707ea8dd0a1614645cccee18d68658032b032bc0f220ffe0f68064082990256c246aa87d379d32b644ad848d519b4866e432d032e80d380d3e069b332682002cc8512b61235466d219b90cb40cba067581a380d380d3e032e034d81a8e3326020622669098c0857198005c4863523ffc11ac0a9a058d9bbb82002cc51080408d60242219a519ae865a032f019640d44270e4677a82f82002cb8865fe866943352335d0cb40cb7032f019640d440ce7067781a400818899b44cd2973010ae04be42a6056582002123109088907446b811a437f832c9138721031214e865a065da251c199c0ce6067581a141a1e069c032f029b913368d37051f212f91636061a02a61649820021231658404844483a11a437f832c9138721031214e865a065f2251c19d60d0f06ab832fc14dc899b435201350147604ba14700c178200212310854047604cd21251372233ae08008669466ba19680cbc06590351033bc0818899b44cd212e9372c100109188c6a42010235815341ba14242253700cd2866a466b2335d0cb40cb7065d019780cca0cda033c833ec0d18069a0351035ac0cc20664033e01a181a740d3f06af81a241ab4069002b2ac9f4099c327e02e22ca100928844905270107114dc8ba704bd828f90c8c2caa0918891b022907c5d0b54061a16550bba352d048c463523ffc0ab28b1b193822ee80b288b2642292305d0c84091b16b7048c463521565163605bc05dd02efc0b288b26460ba19083d5c8c3a424e025e8818422b8117c8d8f4364a1b290d780d7e036001c481bf60e0605a31e2582d8816c009308640452b84714234a4f96080089ae420c09ab89e384e2846b012e4bf7c226c147e136208c088bf44551eea83f0a16145392aab7429b029a938c41001091885360db6235ad1adc86b8432d032e8197e0669032e033780908b213120f040042462c8740c6086b246b5251cd0cb40cbf046b011a40cb20cda0336010310928923537050400424621858185e1f2c096ea4e9428c8923209cda235808d24e321aeeae69435e037e80b5c2d1a18d4b1fa173f818c13ce80c2e063da7c3d1adc86b8432d032e8197e0669032e033794dbca80035f4959031841ac91ad49e3a432d032fc12b4065903361f5d86cd89178246230b80a3805fa064722d5927bcc7a4635c2d7c83a47c411c1c29ed8adc40e14f5a8d7e031f2e2e848d29f78127c97be08e208df12f9a1af01bae0dde4bfb0fff12dd21d644da48f0e03e601d681cae07ec47ed83f5c1fbc07be04af8c7144e6c074158ab0c5ac0f528619638306be46bf0389c2022b9460802b1a203d921440122e891658b62233811ee054004eb872c5104c87a1451b012e0107e09ef48c501a091a0c87e1465b832e817ee06760356033e8182e89ab44dd9e84827e0c5d914f60a7e126627ea81afc0d9706ef8c64460deafc70f5083cb90f4284b802611e848635233ad0cec8cee4677a1968196e0cba032f033680d440d6b034101a980d1206b418a129e050a6406250f9f8171118f6897705f7827bd163e2eaa122e88ce18b62275c396287a1451b012e009841dee13df30c45c750512048ba245908e208df12f9a1af01b1e0dd706ef01c0062b48d7e035f077894bfa85405e1b0da607138b9652022bb861b368d9e435e035f80da207120381293a832ca32f90cb40cbf067581a901336899a44bba28f836a278ad0d840e2a20230c6a4288014480f6487a953c0a7cfc498031ee1ffe0e5618962c4d14b7485880fd92ee558540c4bd0b100b0e613f0fff07e322c3c743c3ffc0fd8b0e044330c39c0eb230ea1772a78085c8206b246b3a1ad11ad49dc41854019681974065e065f819640d440d5a0348019b01836860e51568c3d96206887b07570393c1f1e078203ec23dd81f6e0fbb07df0b9a547ac1f6961fe0e3603a4b0fe891aad5e876d83b3c0ed80774077581dc81dbcae695c610e57039b03a380e7c0738073d03a180e8a0e7e473fab9a44e6cc2b64b74a6d2443d87418256012c012be26d31772a35a93b88c2d61cae075a185fa771021702ee61772a1d644b74a6d2478701f301fb60fd707ef01ef812be074158652150060942fe20fc324cc46bf01af81b3c30c41802b05c853f04045360c89165047071283e603c384f5c30ac4256012c012be26d31772a35a961500cbf033607ded856c246918d68da605a71070977d8e6e83df30aa84571dc287ef0c2643a0c31a90d648d67432d032e80d440d6b06ad0a51460dc96e85dca8d67465d035686112183a1fae0fdb0827a35f80d7c0ddf1844096e85dca8d67465d035680c1ca7b508088926853ba1f866106308408088c0a03f0ca44c3d0c2b6c525a307b0307217e00bf42553583b26d286ad232e81ace2ee603b82b8e13f54104f4289035f81b2e0d9e0200a246918d6a38342db02dac0c8085b2024c21b450d7806c606c788800117e846042bf01139084015a63b8810b803f0a1d6460942e384288014480f6487a953c0a18943e7e25f642d4017e80a3826870c1d1cb145fb86eb05ddc860e46aba1ab11ab4865a065b832e80d4c06ba0663033b860680997425d017114f348616051d9f18820022618130e040c42e2220b8185e9c8e080084c204cba931d082c416615b6075917ec81ef812348c6b47bd81d055fc4301d45a72e6998030c01d6018b00d17e3816b85c748796428801448375807b143d42a295098404b85ff105ae0fcd091a4635a2d380b5c1ea10f4105ae1dbf077057fba3f5c5f8e2e3a4288014480f52861903d9213081e5c84b8176224504f424246918d68b4e17e38b8e90a2005120f5083cdd1e6c8792430c812e05d888a3606aba1ab15cc6865a065b82fd93e7c29ed7b5c1965197c865a065f833ac1aae06a40e31899b8d700bf595faab9a65fa2851402d703de90b34be960b5c2fc303de01d015f8e079657e401e8113ae7a86376cbc421234889b02760be9d2e1c16685f72073c5f4b0d0f4344a196819740659066b033b96af4123112348c6a57d2a28a814560a2e048f0247c18de063a17ce229ec3d42079c57d303c994996af852317292c5f1b2ee655620b9040d648d6a432d032fc0cb2066c5e51048c4635228a814560a2e048f0247c18de063a17c5aa4b05f1a079c44eb816c0fb84be1110cebdf212349cab07932226c523211074495140894960bdf14db2886b065f27025197e0987375b0fff144baa3b80d448d4646a3a306d0cb40cb7065d0301c1a7c06a1069302da816b60ad7518f0f97063523f6c5e8e8c1f030801cc80ec40fea17348bac55d60a73006bf09b701b3c0ddf03ff216b81954050e062f21fa10d6486b446b5219680cbc0cbf032c8336819de066c179403ba95e1a1d1a1cac075906352bc990be205f207f3018315cd22eb1575829cc01aae8d5a46bf09b700cb40cba06cf0377c1ff48659066d0335819dc05ae028703f395e500ee757868744891a816696af43f5c5cd22eb1575829cc01afc26dc06cf0377c0b5c27ae485c077105e188caa02870bc3d5dcc26d903a0213b00f2c9bac5ddd074143b82bc0c200c10055dfa0e8f427601e6937582eee4ddb01dd9122c918a444b8209908640aee0ad30a1b175d0776850f0bb78246a07405773216680d648d6a556201968197e065903362d5e8db506db0514ea25e1afc0da603811073845fa10c0413416680c6086160617a55393fe0401848d22dd90950708618d48cda466da19b919bc865a065b832e8197e06a806ab81ac81aac0d47035c0306d0c1caea2114a2ec98351035ad14a4a4e00bf885c443210177062f431a91836860e45fb017e44b54a59e032704e013c0c17c4e26c14381fdc2eb646bf2eb18284093d12fbc1c081c4e10113c4b0e275d4f2e735734840450e248e27435e035f81bbc07055cb110115c7d066e485aa4718fbec18395d2a31aa1aee86be435e035f80e000da620e70deb437b21af01af6070007131e259742194b914a238185bba1c141c3e24ca536e0315837a818d20b628a021b748dbb435e035ec0e0006d2071328f8860da183917fe6ee2144eb7ca137429ba0d448d4743522196819740cbf0334819b8197ca6de0eec85a01f7f0ddf4e650b1613980b8f95cd20d7e06efae588635a32b8195619020b321f6a0d7c957146bf036981c4e9dc20a4c29ba18d48d5746ad2196819740d6b06b3a5f9828824fd832d01aa83024144940cc100516ee8ad642b5215440aa42758173d091a435f255c51afc05b606d30b8b90b64126213ce29ba1234a736435f255c51afc0b6b02db2e2d866d279710cb4794e1b4c07020713a8f88e4eadc9858d0a0fd332ca4b93454287817ae99fa10de0bda0a781c918635a389cee3c9c3c200c2d5864746de4635c36994474a158895c1001194c0ca7032a032a80a600a66029a029ac0a6c1b6c46b5a1ad91adc8d6f435c21968196e0cba032f032fc0cc40669066f833ac19ee0681034a01a701aae067e03420353c0cb80cff069b0351c19ec0d27066f0b00d5b8c8a860543815140a8c0726075383aa80f0007b807cd81f481f540fae459f8b7c473dc71313a4c123109600b1a16eca29ec144c051105138b7551e9c8f5f476d2219820908d7e035f0377c0e0a276103e52235c164c848242d493f49493a13b00f288b4f5117048c451301444144e0f4e47afa3b6909088907423413f48e4e89c444e648d7e06d329ca820026b805aea8a7f053d8b6d85b56875116c207a1113348e7a420b0275c0818adac1e750400438c8b6103d08899a4717a105813ae040c471f2109167a41d64080084014246224695abc2d840f4222669082c0866020621090084a2cf404cf0704138168bf7025c026b90b40281844470976509288b6702508162016ec8700438121af01afc06d106cf02459122e846549f5040056bc0266d084c040c4417010505af48987168e29fd84cf026a8e084132857921bc138210401448d2b561103e041004430221c125c071903988399c1cd48b3f16ae0b5781c6c895f0717a2c6810f608be4e4e8443139949b645a8c266a0a220a2703902a0bc71b4b4e50ea20ea6077f01ee41f0c07c403e322cfc0b102d4716a421444144e0f5e5417876c96a2a9bf82580e7a95f6099b86e7a1ba50d780d7e06bb8377c4e648866139b026691336abec0ed92c8344330b3800eb20401448d29b6459d0895f02d00b49d082204120232011940ec207641630876682002b4005a082d0a04cba109808188827167eab3e85a32b3e2130e0c07082805c4858d09b4459eea4cc4d832a48d3f5422df4261035f84208077c46cb8387c3df680ee080084ca020b0103108482cf459fd0ffe514123a394968387e0e8a8b1a43b32cfb07d781e454974b3e550e4a1be59ee07384efb0b1a0d832841167842719137e9094425d04ce848d2b0d9115c08bf46c7a80e80d781e3020db0edb03ba03bac0eec8ecf03a4839b90960b1460800840145bba14f85970277c136c83b6c0ee80eeb03bb23b3c0e920e6e459f828980a220b1a126621da91dac8d7e035f0377c0e0a26dc13b082b591dbeacbb0f422105812ee040c42e22211c176e9cf2080084261335a71d820021680144e0510028903ff81f5e0ffb03b281e440ecc07b643d723a3d49988d7e035f0361c0e0a2c9d04cba1098098a040c42e222a780828adde0800840145bba25bc0994041604bb812e0081885c443cd2211c084a0bb70413227fd173c889602aa0211909e409e6023902c6c0fd48b4f164f099a44cdaaf2412de2c5e1637ab1e1144e051003b28a0b43db410014ef82bec03bb228980a22076a476b225d938cc10051234ac5a42088104808c20464023281d840ec8076655f602cfc0e928736424522c68e54c12c012be277c15f60e6e962809df057d80e6e476d81dd01dd60776476782c69493c23f80b402c49162121d151634087b43b30ffe51412387d1d1c8d7e058d021ec82441d6437822c3b439f23ebd50e4087b50df2c36561903bbc0f34ac330e730779039d21e951634a48e08028b775611212d80e708b1a043d86c193e6ea104045702ff8117e860c501d02fb927f41001580cac10139b09d254b8a0b1a160a01711098c04c50206239dd12ecb04650580977073baaf2873b435dd0d7c86c1435e035f80d840700070f0389c0e0cb0121d1e887b525d058837b50fbf47db83eec0eac0f8e075701e081f7c0e4f07bb03e3c578a099a44cda6f041e7cabc615e483ca957d8076e44af8289d5f3c1001120e8484421501068206410010b422bd655ee01031098c05c4473f225dc51eaa92a1e9f097607a7a39f9147e28f549f3101c820029714579a05c4426301314081887b044bb2b6f9416025dc56de1ec2147e9ea617ee04ba0e4f060c84eb8e7e843309b640edc9b7b073f2257c144e2bb342760275c1e548f3e45fb81831212884ba0e1fa26ec4cbc10011234a5c515c221328082c040c44270109408482b8d026703ca920620f3e55cb225dc0b888bb715c881781188c276e125921f651afc06c906d30a6c024c427681e9e89ff051f89ea43d8417700a0407b04a9b1ed685fb812e00974060c44ed0425013fe0f3e53d887b082002265d084c043844170105408282b7702e222eec56ea060c45fb8f2a82fc02d3c575c1314130e1eb803d823cf913d61dc54f530400455d8ac9110cc2b5f429a029ac36d88d6b432d033ac0d1c2b600fea2ac393ce04008200224691f2e2ac34258812c812cc0967071d03a5c1df60eff03c401e300f1c04ea0437839bd1d9c84b0159ba14200a62050e0285014303c860790477ba1de91ddc9cb3032c0168420708a3f12e2835f81b4c06e94f072b2e44cba316c19dc8cba06ad0183917ee1cb346192b2a1561a3eb909d499fa080084b204b301e413d0884ea55890f97020023ffc558684b102590259812ce04b4071d01d281d2e0efa077d83bfc1e1e0788078b21e300f1c0b7e15832273c561485340f1227b08266233b919741b1e39670e6f42580abcd0a102afd03c8232a809d42ac409990a270513014441d9c877a477ba13a809988ceb4f3806769578229ac218e6db218d484ea0266233ad0cec8cee433c21968196e0cba065f835ac0d040d5f06ad01a440c1c8c1b456722fdc0bf4054a077729e4418f6878443bc2325c0c9c2869156201e410c38065813c72a7fc3c9e28f502a123b390a340a3f050d813d83bd41438f0143f5955bc72d5273a355e51ea8d77435f21af01afc070006d3289386cd81b514ee413a80eb22ab247bd8a574e5ac100118d4aa4315020a80c550a295d14a702b390acc854a054b8a9a50818865a02ac0215808520cce066f8355c0b88860e460da35191a8e85fa02b8815c0196e0cba151ea19c80cdc0c9b03270a59909188a670298812980928893a450d8143046dc100109188c6a4515828b8123c0c6f031d0a998159c8566454b8a9a50cb40d5703072306d455a8bba06a321a91196e0cbf033f03558197c06044a17840c8200219640d44a67608008fff0347234791a3e8691432d032dc19740cbf034901a680d440ce70695034e81a7e0d5f06ad019e00ad805c443072306d17ee0bbb04cd213310a1c050c061d012f9152e041a150328ac8653819500a680536151883dec08008c6a463daa5741ad68d6e432d032e80d1c0d4705672a6782b34100109188fff02de017e0152c0ace4347234790d208691432d032dc0cbc0cbf032c819d00d3406a206b581990199e0d2a069d034fc19ae06780db6224784b98099a54160266d35641bc104c7212e8174e042a04478241c15d688da058d816505ad42a58a8dca5890d1c9fa31a3f1b812023058a045729da82b60a4e42e2416283cf28b5f3cef0d8f4364a1af01afc06d106cf292f86fb237dd0df886bc06bd835f81aee06d1036701ba01bfea6d618d6858a539706bc06bf01b001aee0d9e03650865848bc1628fdec17e1333c2cf9497c66cc6c7c24691aee8d7a435f21af01af60d7e06c781bd81b4c0de6045f22b6808981f3950631f393b8f07025127054a056721a390d20865a032f0196419b40cd7534929bb0f33091a4635a28bc0a30150a0db828374290811304db4241d535012120802891a448b2245d49bca22a091884a10455812511176846c02d48111449d41001091884680235138c8483a100109188484423486e849c642a5c0b88855808190caa14848a40525aca5e0396aa5b609188c6a54bc8a5a50cb406690687834581aae060e460da18000c0405c446a3a1a9119740cbf0337035b8197c1235063da47d009088907432287ad4248e125252eca57c45f7a38988fa296d83472347d4638865a065d01a881ad60d5a4529040045672159915366d720d2c06a2149985c494a9a72d4152ca56e5212a56e08008ace42b322a58152ea50a471285fa52b32901145105c486352197138c2a381465d02ffd1ffc2b39158e9cb54e30a2ee91c0c31a90d1c8d1f518e21968197406a206b5835680c1c85f802fd22ab8557a94092e2a6ad8557105586352171117740bff0c1c85648808a89382fc0ae78635216f00ba0060443260c5e830002ab857bc190116d68e0e4f68245e4b8a99664f6a40460bf204ba3c791e170d7d0d7e035f28f5859fa923925aa2eec177c794a4e221c9d139990488675a33b90cb40cba03510356851ce1712080285210291043bd22380d7e521b04014713a7de51afc043c021d1445835f022f908c0842c4def29040307253c51ab485d42aa305d102e904f645674a3f917740bbb22210c1b518e035690acc8cba05df918c93b80b76845709c786bf06e48200a10e410ee209a0800899a44cda1310dd1c355d51a2466e51d207b6450f87ae8288828983d3431a90c1c8c1b45fb02eec17fe6e3e0c42798a09188c6a42e222ffc1776099a4675a33b90cb40cba06b581a2418f68a2a05158a6e82002355d1ab4865a065d0196419dc099a44cda1318dd1c10010d448d46435221968196e0cbf067581a500d500d57069703558197c099a44cda183918368bbb145801031097228ac0bf9040042140215c130c7a1e08008837020c0ae6867706ac88cfc17e40974450e0c1c8c1b42fc9094820021a890d48865a065f833ac0d1c0cbe04cd2159949e66f72212805c4460da261d344424690b140b7645b5816d850ac126218cea8890c690bf70ae504704ec70b774635a30fc0c3c0b9e4314864086aba35690cb40cba0351033b92e6412310d448d47432d032e81a1e066e091a96cd83072306d0bf4958a0e7c8b1a1f1f11c6376f040145bba2a38151e073e4dae8f8f9432013a81deea823029487788200212c812cc04b4027528258275021bc1836a38150b10a6a091aa6e3060dc3569508e9f363c0831ae19d68cee4677a19681974065e067f0341c0d120cd713c1229b9090084f113b51ab150590cda43372196819740ceb032e0351d417c8410d834246918d68498447521b510d840e2a3b8f091a46d301b7809308a57045584e58f332295c24c49b641334a28f42002266935649c6619b4a789432d017e0f02c142850427a1220be94744f230c6a4675a33b90cb40cba0683835683c8e14024f6c245e1cec89d71e6d0401448d22ddd0c10058a04eb89f784ff6849842e281b450da48da753c501af01af606c006cd81b300dec0e1706f38245908fc8c0f056d02179141c100512348c6b42c5013b04fbc04984368a1b491b4c86d4435e035ec1afc06c206cb0366c1b5c06e00366036fc1c540916423f219010c90081a05af013008acc16d808ac1abe4836011e8122e840142c502dd92ae20e06441321b00107e06ca08bd0679033e1fd186aba35690cb40cba032c81a8819dc1cb502e2213144cd41628209e9164048d2162847069ac4102b016d839ee12620a80101153da8741927d891a82c51ed0848d289f408e0126213ae9e761cde89d70ef11bdf0f430c6b481c26b351afc78120a5225f202a12245922c81ba64ea28d7e06cf0387d3aa417110e82a79a02c51ed68259025984cbc1001396289870f42226693dcc84b90e5a8109021c4100112cc09673c8d0c6b42c507b4022407ef6161c78ae19b4866e432d032e81aae0d47452d103f0a8505260a03061918bd06bc1c3d09eb45d389ee82c42748829a273a8240a299c483419a519ac8cd7432d032e80cbc06a206ad01a412b5c24694e4c31ae49cc0401448d292c949da0d7e048b2245d1b4c047002390126108f4209a16eea6dc13ae896ac56b410053a28a6dc0553815a9156e209a4e6c0917530d0916848ba11c114749b7031a4246918d68da603810389c16ec8b5e05afa724939b0246939521c9d13992245d122c8d7e06d301c0816ec893e0254049885cf21550413414d836d88d6b4a1e9f7b8200a21d810f4209a1afc0705070fa6e4848d231ad0e088705435e035f80e000da6071382dd90b6205b008760498825d017e45d548238368c9b702b542e790aa892b2098a04ca02e2230dc4f7c1310206431a90c780c7a072f03af8356a9b8c246b04014e26010e937bc10010cb2067406b58103136d808d6024225fbd0cd48cd6466ba6f84196e0cba032f034e80d520d5f06ad033bc133488d64ded043c104d04004201025d835640837025c8263917760c17460da8f94187405fc456f8b2a84bb025dc081884c60b890b77536e093290c68856a456b217980bb42e7a37ac2dde0a4804c2493704004433821ac20646f6c0e82a6d10fb507e542cd0770858d1b5082f60fdf82f60e8f848d28a0022568d7e035f0365c1b3c070e048ba2459451c26a14200a246918d6a53d5357a774c11ec04a8047522dd9107e070146bd81b984d60863e03248961862d489b0523424694ac012624cb2268a4583044ad1afc06be06cf0245d122ca69f048d295840a849d893cbb091a45378253c093086d148aa81af01b1e1de2073f2161473fc329c0a6005360db6297651ad685a904470196819be24ea4cd4a3140e83118d1ab50c6a46aba1ab10cb40cb706b581ae818f685fa4b5d0400463522a1c0a880f6e07cd01f441f1c8ac7518e21a391a3e8690432d032e80cbc0d6b06ad01ad0efbc1054206413a84b740f974b8105fa4aa70b9f173d091a458d09331360ca2df46bf01af81b3c1de2502b0363d3b1244de0fdc05880895a35f80d7c0d9e03760377c0e0a070e048ba24594c3426150200a2ddd4bfa883f0210811c408441d140e9902e791ef60b9f131d813a81d1e8caa4c7123834d7c816d92f7c24691f2e0fd607ed01e184c5e25ef425408e0c3a0c7b5849f286d152b001af0448625f204db8373c0e00054245bb2291c33868b670320895244ad2865a06ab8952c60bc100508e40826421902cac2b4c100512349e2b024c293f40950094f023d02dd9104c87004380a20fc0844118f035e035ec3a6405694316037a815de85b0057d9e7c8200a2ddd104c84324b6f0c7b43120c5e828507b68635231ed45421f864a02246a123488f6029494108200a2469093086d1436921af01af60d960366023a9103411fa0bf4323a080084b204b3012d00ef49e8444f5a77a433b42d79290c3258635c123118d48c7b435b21ae1196e0cbf033903379159c3af81d369f0c4f1e9065820027c74396a05c444cd2266d098c7c6e123484a04b190b1708c105da05d7063483c303f580fb48f7b03f701d6524b43f7d0fb485980fcb056a42b4a2eb82ab412312bc2889f09290c6a463da51f0f1fc30b86474267c2724366c48b42a985cf431a94b3c0c5e43592359d0cb40cba06b5896611ab40c7b464d8c1b86352189049a831ee18d48c1f03080c5e863521a881ad60d7602e2231ed17fe0c9e52b4893343db470c035b435f8826c961d27ac2ddd18ac0c6745e38a0e92aa2557886a8b778285014303d34162873f41005104c945508fd040044bb825d882ac31a90cb8a381465d018091ffc31ad0c808e264713a35ec1afc0e1b08268316925942fdc0c1ca56a0ae91b980c1d14dd0d590c6a4351035ac1aec138f0b890c2e030c2553915b0c6a902b07418635a1b450da886bc036101c001c540b7645b5912092a0815094a90950a0b141d06461092d618d68d9b037f03878122ea53018cd0bdf18cf073945fb8e7f8a3e07a18635a366d20d886bc032881c48809488e448d424690dd28d7e06cf22398200a94c42256a28006bf0365c1b3c252e448ba941c1034228e11d504a01235064802cb0b668200a2ddd18d686be06cf01c301c3e24b244132245d18cc85c50324a4ef848d294591afc0d9e113e82459129e05424374235ec1bfc2d9a18d686e907139e5f848d216d80b100b76438021c090d780d7e06f5836780b02894e122d091a448ba13e018cc8e1e435e035dc0da21dd30931224309b30917527c89168ee98237c24c4246949be41360928852520750fff0fd910383a8d0400443702b39106e266e08e404710c450b7746cda1b410d7806c2038201c45257c2ddd1aee86c1435e01b081c3c0706495f08f6498d091a4635a245d122c8472046f01261129e0542464b0b6686b5a35b90cb40cba06ab8351c3b8c306e0c4c93161634413e162e776a1c3e24b245ed8c67829209c6846f0498863521711497086a243261e3e82462147020748c3604fd8149413dc846c092905c446272552c6a34926063542c681afc412216ee8705070f82e7918ce85d618cd0ab6104d0432104d0c6a47ff817e817ee0c7b45ad0223c0c0442960c4208e606332245d0e2286c20da106bc1b370a1613ff1faa0f841e259200218d91814246918d6a46b4517814600a32072203e101f190a848caa0374235ec1b6e050e1242a16f123e431a9480086361181291fc4616901e17dc05f802fca476828708c2148e48bee02fd02fd81eee8f2744db2226c73d418391ab48cba06b38317d0bbc230b35510400424628ff910fe04400221039781cbe0e660403010140e688caa121aa16f04892060e435623569196e0cba068b834a81a3e0d670287031a946108c5f4318232180bbc061602ba13d58635238b90a1c2308431b019040bf406420f29a1ca10c60865a02c60359d0d440d6b065d03568213c1f700e3d242003072355d1ab4865a065d01a300d2c06a2068f8359c0b88850e06352518448008c5f4563a19301934057c0ab30e2e520a217e00bf20728471da16301136046046c7a1af00e24903a0b8886a2432d0355c1836850e48110c6b42fc01ca10a1c2400464b91a68f299f2c8307253c51aae865a0351017110a988dee45ce8bc21adc31ee1fb48ff215ce3f1e1fbe8caa11cca8f6947e88d6e465d01970e5ac8fb518d4a3ec42ee02ffc18f6864247bd23eb11c09cb5863528f880b8886a2432d01ac91ce431a90c84064416550bef02e8031ed0c98062e4359219680cb272d6466823bb11da08f340b8886a2432d0355c1abc06b2060da8cb10a1c794e18d4a3c5118e0306d0acc86ac46ad21779191431a9177405dc05ff8159918f686904321019780d6818ba1ad68d6e432d032e80d1c0d5706a39b98863528ea40acc868e434828c710cb4065e035101ad0471a17120800a3a242ac02ee8463823810dc98ace82e221a890cb40d5703590306d4734a32f18d5050e3e59238903072355d1ab4865a065d01a881a3e1cb5056728ded46fe465a17fe05dc063da1858317419650cb8865a065d0355c38e0183a0b141f0816ed06595193065c820026aa129e28558372704004246231a91ffe0caa030726aa129e28d574356235690cb40cb7065d019640cca0668066d019c40cf20cfb035001a880d600ccf0338019f01a7e0d5f06b388d100b8885d405d302a581536146143172103114ce0a5e02988287814340a17042b0215c085208db1159018a116ae1ee6064d0267915a410010ab005de02062317d3dce0419041b020dc14ce0a5e029882878142e09af026722dd85f7817440ba00ace5160a31c831b0794d142e8b3a18d48c7b4f962193014340c3b0c5d065a065d0355c1adc8c5a196e0cba06af8359c0c5c9ee7456f068e468fa196819740d6b06ad06db060dc10902064162820909b0646bf011c00d7c0d9e0f3ba19682c52237865508c1d274a72d626fa7f4a18d4a2e71178218d845fe05c44f96078f83514100128c222f142e8018c10d6486b45154819680cbc068c034802b1d109c156626b872d618d48c7b4f29a19680d441e9402e2218c1233041861ad68d6e432d032e81aae06b206a384ab43074412122c8245a09188c6a47ff816f0155c05de0a15811e00c5c88a6061da32180c6c093a02da22b3863528b100b888d4646a3a32dc197406b106b7018a115c42fbc0ba0154f0c5d0c6a434721a410cb4065e06b581ad018f6864c0c5d12260c5d064218770600030122b089e28129824a431a90c6c18a2454231ee1436050e0eed0ace4dca856682e222ffc63dc1ac91ace865a065d01a881ad60d5a114a0c1b86b5a35b90cb40cba06ab8351c8a2c1005122c895746cda22bc8504171117fe306e18d486020300031ed20c21712098a17121234a27d024c21b450da886bc036101c001c540b7650d40c6b8219058085bba89dc635c24691c3ca275226f0401435f03678122c8917423d105c830881848633424691c3e871146bf01b080e0406d005bb212a048b4100512348b774635a44ad1afc0d9706cf01b600e180e1f0ec802459122e847a0254023d8129c08ea45bb210840e008701435e035ec0db20dba0389036dc0c8084da42682892018cc8c6742eb06228635a18a4193e04c909cd205718f7091a46db236dd0d780d7b036881b380dd004984eaf8916849f0917849f891a90f3229f80a700a77111823fed144e1dd212348c6b50fa01e440eec879a47d783ff80a20051210fd088311254044c02302363d0d9086ca435e035ec0d8006d90378837ac0e080e1a0389036dc1c0c1b6e4a0402b6816de05b210f9a46503164881d121e1ac4104e250349f2c246920908d7e035f0365c1b3c21ec0200a22fd39f40826447502178244c2cf820908d7e035f02d7c3cee8272144e1dc216ee8c6b432022dac3cf88605060710c286c7a1b290d7806c0036883818f2842ddd18d6a1d910e1218440c240eeb47ff219600b4210484633235f870fc246916ee85cc05cd03fed0ee8865802d0841211afc06be06cf02459122e9de250820363d0d9486bc036001b441c0c1d230931091a4635a84b8428221a4476da3ebd1f2c865810a88413d3f541b0646bf011c01b3c0e1f0f3b82459117e894e024c21b450d78070005bb22d780b2c064043280c6690caa19602022877643f521c491c4e8b3e035e035f8360c8d8f06cd81af83bc4245a4312077643cd21fa9167c104f4d83235f8420806be06cf0815904c48544209e9faa06bf01af81b3c0dbf0372085e80ed087964d832245908e01e773bc5040150aaa29bc0a440521051f880e840ac0bda1019813b83f3008bf4e7d03b381dae0ee703a401c680ee20eda077501da5113c08264274042e010bc085f028203b590a48050a0261072d413349444395f214f508206c1816be3b7e0b3c05a11dbf091a50a103b7d0b3c1e770da8079e4117e854242548126139ee8b5e338705a14131091a45bba1720172e079143c2a3b3d0cb00b3e0827a6c191afc047006cf079dc366e0916445fa253824c4100516ee8b1e103e884651036040e02e402e5c0f228ecf432c01684209e9b0646bf084101b2e08ea4ec486d18e17484583b8415700c0c160212348b775081a2e3c172c0faf432c01684209e9b500d83235f80a848d9e048b2253c42081b370931093e1235091a507881e690cb005a10827a6d40360c8d7e02a121af81b3c09164ef12253c1b1e86bc03689c198200a246941c0901143892389d1c5486bc06bf01b081b1e06be036a022fd08c09cfa022610229067a113008c08d8f436421af01af606d90389036dc0e1405b241a705a11fbf0c6b505f0190109a074120802891a504c21684416220bb045fa118139f4089b1061015093fb4373e123484a9024c27bb0368c31ad3ef2110b3f7b091a4635a363d0d9486bc036001b440e2406ea0f2f8498848d22ddd18d68608031f082643588209c46c7a1af00da206f106f58385809308ada0f18016d808ac05814f1a8aff8200a22fd39f4511a15b682321234904f4d83276241afc04984e76036780da28916435e0363cef14246918d687e44896811813da00d8f436521af00d8006d10375012610a848a5a234d0a7a0537881440f22076503e281ff80fec0ffa039a01e400eec879a47d7814880a4211bc048d231ad40b0046046c7a1af00da20712024c2190116dc205a102d81e9508ac1dbf44139db7826e1f70827407dc03d2c226cff1417e830742469360c8916424f080e8ef1410051234a03842d08413d36a01faa0d83235f8093c0d9706cd036781c3e0916501d022fd08c0894e042f020fc08fc9b1c11d50c6b464b111c83b423b6c1d9e05220290a0118200a246916ee8c6b42c283b7911361ed00d6204fcd21a484604320235f81b1e86c845b581bb80e0a0e1f035e035ec0da206d906dd037ac1c560db7024c21158238a11b605cf21340ff6431ad401684dc0fbc87ebc3f9819020802891a45bba31ad3fc60ede444d811811b1e86c84364a1af01af60d7e06bb81b440db20deb038201c481c560db7070f8126109a0064045b704fcd08ac11c505cf2468417f40826426d210c8175e0bb602c12327c31942b6c12348b66437f237f90d780d7b036881b2081241af01aee06d120450b360ee108e6059f1b06854381510563c7cb060dc1001091889af44d5a21fc4cf422b83ee08b6b045fa7edd16ec8d8f429082cfc0d7813e546ed037ac1c5611c5234b1e3002a126e7d0dd4845403601f048da8a363d0d7806d906dd0267c115c0c0e09cb0700481f1f588f1a2363d20ac7cfa0e248e2a435e01b081b1e0700036a1045832d032e80d440d5a03072306d0bf0722216760b3f0fd5076e459d8edf848d231ad209e9b500fc1835f80c8086be029607d600a848b76425002db8223804984f1a01b45148c86bc0dcb1f7a0fb51f3e45af01b450f2c86bc06c79e7982f5017a02e247a803a442cec3f2c1c491c4e8e2a435e035f80d840d8f035f01b50ef44100516ee8c6b4457022fd1b1e86ca435e01b001b7406f106f581c481c5606ea08089f52825c05fc865d019b891ac100128e689074f1d211a8db141c011c0c86bc036001b440d9477a20c809f4f42a41f39848d231ad0c808b6b0296030383e729e7c42a121399238a1f370f6222b69140e04a027e706240f65091a4635a16c8192c1e3009310b6b060705818200a2ddd12d604b603bca22b8117e9dc009c906c90ef922268230431a93e440c7b46b5a35b90cb40cba03590351c3b8c317e18d48bff0326017113dca317e396a0977133709760819067902671e4682d40c8e8635233ec1ad60c7b46030293c27142dd916bc44ba18d486a206b59e8682002123108c408c713dd0e064f81a1b00115406ca117f0700470321af00d8006ca045fa118108ac6c0e12348b3e0d832413d08e00d7e06cf0245911ec1eef424c266f4808c11c016bc6d86188e31ee0d7806fe16cd0401444b82268d824286862fc6dd4635446543514246918d68640452b02dac0ca49e7c438b21af01af60d8f06bd01b483bb2126208029b064827a35f8209a883f35f3091a43892389d1c5486bc06bf01b081b1e06be036a022fd3bb2408e18d688ae045fa363d0d780e1a0389038ac0c5810110320214b0ef5c123118d4851613b7048c4251138d8336248fd197e05dc06b50c5f87ff82b7c5adc31a90cd28cd643362196819740cbf0351035681ad41e8318bf1a973c910400424621188118c120a0bf2135a080086b2435a219680cbc065906779e91863521a881ad679d60818886b20790c6a4675a33bd0cb4065e0351035ac0d687a1a15ec18123ce831ee21781b4609d4265e0c980c4709560c178635219080c2a1dc6182f0c6b4389038acf164412127cc78d216bc4472106c121223a217120c608c5f430c0311c2e241968196e1e6a4341028dc08d027ae09188cda06838724c24a431ad0dd20e270f05054286df81b9009dc14160c808a5a0a8511371b9f0c6a466d233790cb40cbf06ab81ac80d70135318371e0918d50c5f48cc0c1b883a0b768635a77246e7c246922aa0498452b84528ec147908200c193060dc31a919f60d6b3bb90bf73c7908bf423021150d46435ad28e8306e3bba35ae0c1c99331357048c4359251cd0cb40468384505e5181f0401445fa73e808a8209a14ae08ab02a1275d845fc194832041b450da886bc036101c001c541b1f18d70c6a4e59a265d19d68676432d032dc19f60d6b033e0776c18f68a3b39130a3f06bf101c8635a366d1b3c86bc06bf036a80e2406e904aba150916dc05220c810d570359018390c8418c21aae183a1c4e404a0940150a18d48ceb4677233bd0cb40cba032f035ac1ab406b4060da18390c608c5f4326122686bf0da6848d21b241b4c6d6e147e150a0d048cb7033b099785b58652865b8676865b86828200a2469117e8460422a022acd7fc1005117e8460442f020fc41341968340c31ed180c42b2113611820802858a045fa11811154044a104d0401448b2245d08f440ca12348c6b44a782968122c8d9b435e01c4816bc19020bb81712147e3d3e0d6491c21acf08bf4272a434c6c7c1005117e8d8f435e035dc1b540826423d09578200a24691f2e1d7d0ebf0763914ee0a3f0291044ad22380d7e0e7d036781bbe070503860387c122e89164210811c8107e0422025402dd90e008701435e035ec0db20db70268013693a641d900747a76340a1c762e215e062221b31d220e8307da42cc07408747a32a8e84c246922568d7e06cf024590950094f05bb215091c0e86c21bad0a7a3a5d0b3e0ebba40450e2486bc06c79d338eaf1d74837521b0036541d0539f48d8f436421b250d9486bc06bd835f80d8006d906db836780dd404d00e88875850a70090f27cb091a42442253c2a1429dc14de05220635a75100e829cfa46c7a1b210d780d7b036c837ac0e0807120715836dc1bfc04d0032022db83a868b66424313f38287014303d7422583a0c74f809108d9e46bf01b24e99c246916ee894e0e87a73e90d908d7b06ff02d99234211c5173d1cfa3a1f0b77456b2745017562e7a14fc1011438921c510d7806c006cd836d80db4091742681d1182540b768635a73e9112c0d8f436421af01af606d90389036dc09a0101104db2192888e42ddd0ad28bc615ad1cf9080306b40c610b2f02d0816801d1e8caa02870741839b839fa274a47c6130c09872e55091a45bba31ad0c10063e049f816c409b089b642ec8bfb844b0460841f8108426c431ad0da286d2435e035ec1b9e070006e70150916ec865114b7091a46bba1af90d780d7e06c78369808c0844c09311b550801048c44dfa29b93516089f0a00848086352732013348ceb4677233bd398a865a065d01978149e06a206b5835680d680c7b4318218540c841094182f086e043506d58e5ac33ad19dc8cef432d032e80cbc0679067d81a881ad60d5a035a0133809c08630495c90948200221b8e17c39bd09d83bba1e5c84ec0e830679067d956b83b4213b073741cf109d83c9a1b368d9e436821af01afc06c2038201c480e04071137b50bf7135d0bbb0b890dde46efa1bc10d780d7e036001c100e24070203881bda8477014944ffc2f682b2433690cdc865a065d033ac1a8e1bb713370bf6135706000b891c030e3d2196819d6099a430506edd1a8c8d47465b832e80cfc067a20b50679067d833f80d6004ce04ed013810a00860106030c4e86b71b6c832ca1971197c865a065d032fc19d60d5706b701a9013369b6c02e221748307419650cb88cbe432d032e8197e0d5706b701a9036d845161b9e86e946eb21af01afc06c2038201c481c3e0e0737b505f20c190b774360a705d0d8405ee05ed81c185cf4123113349bf54675a23b80cb4708a097426ae09188c6a47ff831ed09288bf604d5a1839182e89ae425d022380b8886000b0d0cb70d09086a0819091a4767a1684370004984368a1b490d780d7b06cd81b3008fc245a19b4125212348d77435f21af01afc0d9b06d30245d127c126236242dda1aee86be4ab8a1af01afc0e1e07139b128e0681ce513ac1cea13ae04ec0f250e6e44eb8769820021031196c8cb70333019f8a61c341d0d08865a065b833ac1a8c1bb7133504004477823b8081890a7432ca256cdef4266928880cfe0683827684ffc31a90cb2865c432d032e81a1e0d570337035b8246a1b6c37a7074444eb8f468de804008262099a8334a4668de44275c3a0c196808d26a9e10ae10320b321f9616ee8b3f05bb26c4917b605ee173d0620173d0a6e460ba28ec8f0c1964357a103219b4866e432d032e819d6065c37850669466ba19680cbc0659067782669080089870851017113564103218ac2e7a164c859446430b5b82fc85c482f49b8382002219c10d6040c4af0a32f90bd20bd6065f81a902e2431a90d448d47432d032e81aae0d6e082f8652c865412e42064275c3d0c235815346d7e0a848dcf437521af00d801b0303650460856721599183685d105dd05c4854d040c89bf068e832d0cda88ae0c6784cd231ed26fc33ae28e8336a16ee8c6b4315031580c808b9e4713a35f8382c2f582e2411d8483c35f8713c3b3d11be09174db92428436741684167e1dba1c4e0640438119da83150640867d835ac205231ee08028b7744b5025b827cc2dd90b6444ba18d48ca7212b0d6b46b72196819740ceb08cfa12e44cdc652c60bc11d820642469226c31ae159c91ba09090b3f36b30aaf08190498445588bf8827a15a51afc377e274a5caa10d608670b9524e94206422b845fc373d0dd48dd6435e01b000d8406d103650381c822c6a203cf424690b421b370d91a18201b368d9f4368241b10d7806c0036101c480e100711365b06080368a1b510d7806c20380038381c3c0e2a05bb22f7cd89424690b40056946ef21bc10d7806c003688367c122e8916446f9ae285fb860e88b58b7685fb8356830746c5c0a8499c34503030f8633431ad0a4004f80320218a8633431ad0c688c67432401940320424e824a4196819740d6b06ad031ed17ec183a122e9164209f1ac4104d0401448d235dc0da2082642250498848d236980dac11460931091a42302363d0d9486bc036001b441b54071203750404435d404984295023d89e8c246918d684a002d90150914ac190212fe0aaa108d08f6093108ae1e77091a45a70c6b82d002cf83ecc1005123487124713a38a90d780d7e03610366c0d7c06d404132126108e208f60915091a481c235f81b4c0702071381261202205b616ed091a46bba1af90d780d7e06c79025883609168200231a919f606a202e22425017ce142c09c50c6a42f8817c860bc12f04cdc32e867743f58d44424690d7c957146bf016d81b4c0b5f093111490c1d0669090905c44a3a86a282c3232e834c420991aee86bc0362043e87ff835690d5c8cba065f8347c0d326a560b62462e177e4eee0aca161a080287124713a1af01afc0d8f035f01181112e209a0800842a0427903182002123118d4999d42560297c0a64095b04ad0669834568409043f8110008820442072f02018080a12410d34a69bd0b7805d005f7955b8635251e10cb406b2031821908a3f44a9834b61478432d0339819d60cf706ab81ac8135c0c174318251f1185c5c1218d485bc095b2301c3472865a0334033ec1ad609bf463da4aac0c60982546b32359d196e0cba0667834fc0d74069806ad01839348284c208f309064d1ea15b80b20520a1ffe153d4a99856502c343ffc0d280d2f069f0355c0d64060e431821854185e0ba605ad02ba82a66161a246a8cda466da19b919bc865a065b832e8197e0cc70667019a419d60cf7034701a501a5e0d570359019980cfc0d47035c0317d0c608c46030a0683916f44ae618d49a0742f88190818f68c4707cb85c48200231a91ffe1428060ba18390be40bfe060384251160c0c7b454302a1c0a880545039303aa80f0007b807cd83e7d0fa40faa0202020381cf68641030b03218185c0565022901f2908dc100942c323e3916760906456d82ba911d6088f4a2399d985b58b768200a26fd135684c104ff025bc1ebe8a1f0cdda11d011ce19c30507a371d0dc88d7b06bf035e80de40826456d02ad8a92c246918d6852a052b012610c8086d443610e2a8635a66c8141e8a6f052b027dd0c8086e0435e071286e32371d0dc886bc06bd835f80dc00e2604fba404416be053c2257040044b30259c1c6e040609e7a48d5180e10c419b704004ccba201c080c0b7e02e098818635265b832f219840cb4217c817ce0b7a05bf8305d31c08d5746ad2196819740cd60483a1211119e62d20800848c4220011041cbc080602028577c3102860108cc93b182002123118d485f10cb4211000882080602028577c276e620608008a870202020380b7c05c02ee7040049208241d0908994744678577c31c0860109d28103108540856042785175188e194a4ca9a196819f6194f09c30c6a4359018c10c8457c618d4867906b58133917ec31ee182e8d5a465d119f8200231a931fc991f0c9905dfc28500c7b4c56a18542ef0882f020d062e40cf206a2026724250135e8c17482d867c820021231282e140009c304d70283c04944aba0133911dc040c4269020d82ab2147c02e22305d28e81a8a18d495200c89a1914134e1248433ca19680d0a06b2051f227a83184123118d4977f0c7ba196819b40679067d81a881aec049442672171121280a4e04a30129017ec09c6463da2ef864f4635931e2177f0c7ba196831688bef31bf0c6a468781ac814dc8630452792268200231a90c8a18df432d035780d64063044f5017401876947c046b06381274a13b14427840c8c51172a8246231a919b40d6b0c5a2125118f685bc04a312bb82002123131809400024a211d8128c08ee0953063190cb406590c5a210310b7808362ad50c6a435904e2818be86304643954f863525dfc28500c7b4c56a18543168865a068784e2814dc8a4e2a3b048c466d033ec0d440494484a029389ba418c10d648d6646b3a1968196e0cba066d01ae80d1213c014dd0400463521018101c189042f8817c80c700c1746aba35690cb40cba0358033581ace09074a218c5f820021711248206a246a32241d0cb40cb70215023bc109e06b2033f01ac420524f5a08008fff0c0ba2a1c30de172a44b30259c1c740e97077d81e201e2c8f1703c601e382f9c97d530b304004246231a908100440022083978091c05c4492084aec0d448d4742422196819740cce0359035b80c608c7b42c8975c82002123118d48fff0b95212c812cc0967074b81e201e2c8f1703c705f39123617da4527860dd308406304321031ed26fc57c618d486b246b3251cd0cb40cb70234835ac1a2e0c7b42fd055088a1a31a9304e14730242218c10cd2866a432d032dc1ad60d17063da1858190c17ee153f04690c0e07848635218c10d648d66432d032dc1ad606ba06470c7b82d703c190b0a0a9f4a298d178200212311ffe1773440b812c812cc0967071b838e81d2e0efb03c403c591e2e078c03c705f39123617d50bed2293c0a48151e0635219a00d240d6b063da5fd40c608d6a465f819b0a1e431a90c840616064301e112fda145809090585278b048c424c855482fc2305e0dc086e1435e035ec0da207120374041c09ed4301c0ad81550465d034ac15d405ae1e0d0a6e4687a19680cca0cfb2987048c4635214b80934051e024225ea8334c12312f8006304359235a90cb40cbf066d033ec0cd804944483a2938128c26fe09188c6a4bd8012110cd28cd6432d032e819b40cfb06b581a2409288a4e027024fd8537431a92ef017874297027a82f4c865a067d835ac23c2138209188c6a433481a141aae0907451f25e5418f686b6435c232dc197e067e066f026fd128c12520918891a464b83018182e84e045fb819f91e0c8cb70a060336c092884a120e30c6a4bbf831ed149e0c060537213812542343e09188d6b435c21968197e0d0f066f16cd863521858190e0c2e0b6a046e82002123118d4975b42048110008820e5e024701711248212bb03512351d0908865a065d033380d640d6e0318231ed0c2c0c2e08dd04004246231a92e5485440b90a15950d1c8d1e468fa1a410d22865a065b832e80cbc0cbf066d01ac00d0c0d5f03448356819ae06b4033c0241d09088c5f431825cc809288a4e0477029b90c508c8704f503018147c9694182f048c4635211a408d0049a061da29b90c844f9208008c6a42062196523e2865a02f8817c81aae305e0800848c463523ffc0a8a054607cfa1f442c8496694b71a5bf42be2865a06b5831ed149e1703053721268146e0a3a0242219a919ae8cb7032f0339c19de04be133706884344a32dc19740d5f066b15ef8635219080a3c0616064301f292dd8848c424c816b80f908aea4695232dc0cec0688035616e482422335919ae8cba032f01a241ab40cef09ee0a6e8246231a92d9686160643830b82da8046e0242219a519ac865a065d033680d125b3609188cce4667a1968196e0cda034401251149c29ba09188c6a4b5f031ed1ad686b8432d032fc0cd206b2066f0241d2c3e317e09188fff0527830182d3c04844334a19a919ac8cd7432d032dc1974065e066d019e419f60686034481a601ab40cef024a229b9182e92480271211440b0c899b45fb813d051f45a4d0cb40ceb03428343c1aae0a6e460ba27a8147c84d41337048c466d019e419f604944b41850a1182e934f46ad22518197404e246770133909a4266e09189679053721a2519740cd606770241d128c10a409c5048c47ff827a8249004e244a301144120e866a466b232dc19740686034c028f917ee161a09188c6a431821ac91acc8d6746b5251cd0cb40cb7065d032fc0cd00cda033c833ec1ad60ccf069d01a241ab4066c0483a591409288a4e04a3029b92c920c7b46030492460bc31a90c8c051c02c9046e82462246c0934551218d4962f031821ac91ace86b4432d032e80cbc0d6b03448356819de060e460da417c18f6864509ed8a6e8246231a92bd816010b0ea19680cd20d5703590241d20be0c5f463da1ae1197e0cde024a223b8aa7c123118d48cda067d835ac09288c7b45270301820be86ac46ad2356d196e0cba032f01a1819ac0cee03450241d09088a6e44a3027a809c4899b42690a3e8246231a92be2865a06b5831ed149e105f46ad2356d1974065e066b01a280908849a14dd066906af0121108d2046818770c6a430b032180c8407ca430721ab1196e0d2a02b9016b83e441001217010320b780b7a05bd816f816fc146d07eb0489423e209074242256482b78840042462101411de1574424d057040c6086b246b32359d0cb40cb7065d035ac0d740689243d061502e80550c2850154f18bf04004246210312a66087f0220011040884048e095d856ad0c300c2f0955a11b91ad6865a199d0c6a47ff818c10d648d6646b3a1968196e0cba0351035ac199e0d2a034c03568213c8c7b45f7854f5182e8c0702c322ba90b50097708dd0c6a47ff82e980ba21461431821ac91acc8d67432d032dc19740d6b0667834fc0d740689034c03568243c0c1746038301818f6957702c321530a41415380adc147f08dd04004202811d8a8ec35dd0d7c86bc06bf01c001c4e419a099c40c60800848c463524894120e84844467810682a3a89460477055650ba00bef0a90018c125764e022a9486150aa18317d2a9e8c06060ba356919740cee13370c6a463da18a10d6c8cb70d6304004318254f51ad4841a065f94de89e30a6e83592359d0cb40cba06b58356895cc18c117548d66465b86a687ff81fc116343eda1ffe058a02c487dc8246253702a36152d44930249ca5dc54652a5204004a70040c8200210682a3c068c289d091a46d3037b8093084560b0105d002fc9414832d143082462497024a416140bf053c60800848c4a70010312a20891f024802568244a121228760c6a4318218540ba00ba70a78a161429ee8669466b2196819740d6b06ad0305d180c14fd07eb0c7b8246231a914540a2b051702478a6cc1211120c8a5f02990256c1fac53be159c91480c1d048c4635253a9145c125c253d0c6a4a72a1968264c863a29b306600663833dc08389442089306594a4f8cb683360484865b8d2a82c204a8122902b3a080086590332833ec0d1806b00206252fc18be863042e802e9c298694c00483219a9196e06610332019f0083889ab089309bf42702301c229427f83144359d0d688cba032f143482002123123e2125c091284a7908800441040301014091c12bb0a4d8121114be12b646038528425560630435921ad10cb4065e034601a4095e435ad0d6c865a065b81a381a344af2292c865a066701ac8257018c218d4868c06b584aac18f6863045f7835991ace86b4465b832e80cbc0ccf069f81ae81ab40690095004af41ffe046e42d601470647451f027624ada18d48c06084a242f863dc33ec0d44109409c5065a28b3065a1aaf06b246b521968197e0cda033614628200212310814046204630124409240ebe03b1139c8919048fc246a1212174c05d10318246603074317d0bc086b2432d0d4e8675899a866ba197819de266e1af48d7b0d990cb7033b099b845fa118108ac4a9e13368cee433c232e8197e0d5a0348943284dd899a84550826835f0826832d0ceb847786288200213591356882f02990484832d0669823c890783592359d0d68865a065d019780d180d5a0348015952540156619d6266e08008429042b89bf821404e082e224250177e1382149e0c06060ba355d1ab6865a032f033680d14123514dd0c6a433ca33d90cb4065e06ab835bc8f1431a9190e0a3b0318213390d64865a0cf3049842a1243c4368c1af06c7c31ad0da886c2071511a6848d213b01136046046c7a1af00da241c60934125218d48cda466f21968197e0d57035901ae0182e863046030321c63dc23b824a41005123493e5435e0363c08c088bf444b81158115404984413236991afc1afa27a8246a10de0565468fa1a4519740cbf06ad019e0182e89be133510110a850691465f819e04cdc18a062fc1540563c1b441b54049842db011584abc297c12b41235466da32dc0ccc067e0229103184a30452829204798332019c00cf8093a44d584488246229380a5c0494449b0c8e82462138509c084a508a5060109d8a1ac90cb40cfb04c384e186352317d0c608bbe06238138519f6867e432d032dc271486b6244d0c6a432ca19710cb40cba035904e291adc48a60cb419662482241a272485dc062fa1ac91ad4865a065f833680cd84e422464123f091a8907863da311c64f4251c5374103108ec12521aae06b2060ba177062fc31a926fa0c1742ee02ffc18be8c7b4359219686b5c31a91aae8d5a432d032e81ad60d67063da311c62fc25182714100118d4861502e802e98174e061809ae047d0269e93510206221580aca868e468fa1a410cb40cba032f035ac1ab406b426a90c6a432ca19710cb40cba06ab81ac81adc0c17462fa193063dc100108044cce18d4933f432d033681ad61235063da241d19ac866c465d032fc1ab40d6a060ba193062fc31a90cd20d5703590241d182e8c5f491aa193019bc8c7b465f86b8863524c3826381326432d01a381aae06b2056721595182e8c5f42c212fa8246233680d181235024a2251c14dc8689465d0347c926431a912b608cf0242219a519ac865a065d035ac0d120d5a063da29b90c9c305e091885320982a1268126e0484420e219a9196e198618d492ec060ba18390b0812f5432d01a380d640565462fa19300ab28c7b468d232dc35b431a90d1806aa0302219300ab20c5f42b2a46e435a410011aae86ac46ad21968196e0cba033c819f00d0c0cd604cf028f90908882f09ad04004246231a90b8886a246a3a1a910cb40cba065f819a41a1e0d160347035780d64066e065f018c1246a11f40483a1211248e049444a3811d814dc840c4643827a811ac30ee0a9805590acb0a4f060312b688f20c6a8617818602374138919f6867e432d032dc1aae06b206a30305d0c6085d00b890c6a42e801854254c31ee11341262149e0c06060ba13891aae865a19f70c0702c20c1b820021231246a11f40483a121124f8865a034601a881ad605c44944235991ace86b4465b832e80cbc06ba034481a40928c100118d4863042e802e980c2a0c7b46030305d1ab48cba068f920982002123118d48685068781a381aae0d5e0359048590c60891b0527011d814dc840c44f50321c11ac0836051f230ed159c856542fc816100ab28c17468d23018196e06b618f70c6a466d219b919bc865a065d032fc1aae06b206a381ae08f344878092884760206220d8159c856542c2055982712269c26741001119e046902062154010ac1596244a86010635219a519ac866c432d032e8197e0d6b06ad035a89154123112b6095a09290c6a466d233790cb40cbf06ab81ac80d700c17462fa18c1188e064218f7066948cda19b123c08cbf02e8035a83184123118d4849a049b029b9149e0c7b430a911d8200219a41a1e0d16034701ac80c609206465d0346c1a8e05c445d302b390aca8584237b04004246231a90cdc0d6e024a2256c0908849a0467811a414dc840c45278215818f68565430a85508200210d0086c103218d48659432e232f90cb40cba065f8355c0d640d6e0352018c10b8885d0030a8305d180c31ee18d48669466b219b10cb40cba065f81a881ad60d5a06b501711182e863046030185463dc12310cd206b20483a18c112b60c2f024a217110cdc8cba1a8f0b77485d218148cbc1968197406a206b583568855c21582acc2f680bd83efe19ae865e0d2105c4461786308635a46b513ac099f08d3a2ddd0c0c058245e709ce85bba46a10c0c058245e704e68635a46940b60190208028c0e02c1210c855d42fe812fc136a0800865c067704288206417110cb41a8a182e91401acf05e60ca5054c0b89065a0d650b7742f30179057f431ad0c1042ee0aa4055a0ad30cba0677099a82d8111c82d8810051234917f421c821dc104c86be48b1835f81b4c126212349172083602dd9122c8700470321af00d8006d1036501261129c117a12348c6b48b5012610da886c20715016c089742469095404a8022f224590d928d7e1b3d0c6b46bba1af90d780d7e03800389c87742ddd0bc405e10ca5104d048ba277809f423aa18d686d1436a21af00d840dcf0380038a80a848b7642d810f982d810f882b3235691974347e0b6c255e0b8885f80c1d099b4307233b91974356a22120712471521af00d840d8f036a10cf83802415824c412610da286d4435e01b080e000e2a05bb22dac32041f9111361e6a12348c6b46d301ba40e040e27024c22dd912ac0b6e02a123258320435f80dd2150a17de323a12348c6b46c7a1b290d7806c0036881c481c0c0498432022db85bb4159913348691465f867886bf06c98296064082d887c9832c016c43f24246918d690f005bb216c021f004984368a1b510d7806c206e7838a80a8486510c81091a4635a2db812ac064042a121c490d78373e21ca246a21d6246a16ec85b005b706408364836980e0408be424c212a85bb41c011c0c8e07435e01b000d8406d1036503758093088be4254854285bba1c141c3e0b9e46332178831a41af06dd424690d920da6081188be8246229b9128e12020cb03f7e18d4905f084a860e86b5a196819d61332196e067e09c10b9e4268026d90bb213621a8e8cba1add06bc0e010c8f0bfd0b6b030285828635219652164424a18d48cda4844219680be205f2207b0b7745d58176031a4293c2704417c84f417110ab2905d1a8d04004802848c82b60ae68267226984cdc26184cd435ec370c1af01aee209a18d4909942f90425120c231ee18d4860c460da17c40ca831ee18d485f220f30c6a432ca1971197c865a065d032fc1aae0d6e0352107e8635233690cdc8cde432d032e8197e0d5706a381ae020be0c7b432a04184183686010b89048c47ff81f000fe012520b6c126216ec85b602d88498848d212b812bc12620da212621b368d9e435e035f80e24070208088b768246231a90922049218f7065405f7860e86538301860dc32dc68d411c8413432dc3564133827041140206412611b1e86bc0da305c4420621a91197e32fa0bf015ca0bf018321c4e101120910401435f03678104c88f7122d06c906d301c0808c088bf448d22dd90954093f0931052a093106bc1aef0d570c19050e02f6099b828e01424537410050d7c0d9e048b2245d11ee0471104d04e8137f0c6a42748409c146c0c7b44d522679149e0c06138d0bf6051d89af86d3022fd08ac1262093088a7104d0b4707bf81fc80fe8404612348c6b46d301ba41c4e101102a12295c0a58049842d9064088008c6b8200a1af81b7e06e204132277808e213e60800848c47a701ea808188494432e232e833741958195e1902

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16243 20338 == pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16243 20338 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110)) (b8 : f 8 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 41, 65, 86, 99, 113, 168, 193, 207, 214, 221] := by
    by_contra hno
    have : (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b43 b49 b56 b84 b96 b103 b107 b110
