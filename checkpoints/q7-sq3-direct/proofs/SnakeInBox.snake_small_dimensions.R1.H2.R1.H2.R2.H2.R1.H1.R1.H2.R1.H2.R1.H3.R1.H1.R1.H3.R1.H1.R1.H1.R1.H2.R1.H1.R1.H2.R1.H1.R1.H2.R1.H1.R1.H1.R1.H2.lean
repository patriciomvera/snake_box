import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348867587))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 20341837570051) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 1105927)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 114908697059469) (leaf 114908697043081))) (.fork (.fork (leaf 114909770817673) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 117110136316053)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 84023517546408279781031942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122712686017380005652349062) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 3959660571)) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (.fork (leaf 6107160603) (leaf 698225385127853240133640929290)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (.fork (leaf 125905692598437) (leaf 125906229469349)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 64324987412517) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 131781917195878797998850196))) (.fork (.fork (leaf 1499191) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472885)) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (.fork (leaf 12953559225) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217821735768159698950)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745223) (leaf 57730333745221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 42336231399437) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 59929625468997)) (.fork (leaf 59928551661581) (leaf 100344237589254090412032012))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 44535523139599) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439662223) (leaf 131406606491791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134)) (.fork (leaf 1712209) (leaf 44535523156041))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 134705007206611) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653068499) (.fork (leaf 135804653068487) (leaf 135804653068439))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 1794139) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 52232641437727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025212113) (.fork (leaf 123710025113761) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (leaf 16309330147))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 57731273269289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192074449)) (.fork (leaf 132507191877809) (leaf 132507057856721))) (.fork (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))))) (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905775554793)))))) (.fork (.fork (.fork (.fork (leaf 136905775554745) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 8389615723) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607285) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))))) (.fork (.fork (.fork (.fork (leaf 70927023825007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (leaf 4276485))) (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4325657))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4211019))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (leaf 4211031))) (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (leaf 4260215))) (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (leaf 4424089))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4424101))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4424117) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (leaf 4407743))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4407763)) (.fork (leaf 4424149) (leaf 4440533))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4555249))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4555259))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 10201686040))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11275427880) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1532043)) (.fork (leaf 548875) (leaf 1597451))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 1794059)) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 10201751576)) (.fork (leaf 1335315) (leaf 1204259))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (leaf 1204331))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (.fork (leaf 94568200896536) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11275624488)) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (leaf 11274772520))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 15771959336)) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 113261241024556) (leaf 14698250284)) (.fork (leaf 123156845821996) (leaf 15771992108))) (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 14698266670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (.fork (leaf 100067638165556) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 123157516910646)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (leaf 1925315))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))))) (.fork (.fork (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (leaf 1794163))) (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe3cc7451f8148021b09eeb5e03212a06126236e43ff0f31d147e0520086c27bad780c84a818498ee0cb90cf2007464ba381d648f28113bc051e051f0f0190b0c3cbb1e4cb9c087ff0f1f8095009ef1e5703fbc0e460eaf03c101ef01f3e07ea1bad876d83ff05de07952bb831df18ede87ff8f1f80e580e5e039a839b81cfe07101bad872e87ff03ffc79043c98039e2f0b80b16f0be6946f0d279003c821e488e701785c3b831e1abc2f83ff03ff8784a3c7e1e400f20809503c7c429081210090404441e11a3fb90b0cf15a1ffc3b870eb10ffe1e19878387ff0eed43fc43ff8784a37041e032f1bd251c8d5f435801b7024a03c445dc181fac9014f1040a2087fe1e128f0190b0c3c5603fe039380eba0f0e03e081f080fa80fdf03f803b796eb684794b8e813c809e00d8e43d525cb43d8c14411ffc3c251dc183fbc0e460eaf03c101ef00f7a0f9f03f501fac0edab75b423ca13c022e43d7e0ffc0ffe02c58fee83ff03ff878780fee42c9bc2f87ff0f094770607bd03f58dc100b1cedfe63c0059363cf07fe07ff83c3d7706397e197cf01a1ffe3c25029081478147e04841d1921cf8169ef08e1ffc3be20fa107fe07ff8f051776a178442420c3f9155c0e5f039b039dc1cfcb4a3423ca17b5e03c1ff81ffc0fff07f721fe00f0607bd03f581cf173808566023ca5a4474aac3aa0ffc0ffe1dfc01fd81fdc87f803ac01e0c0f7a07d003f587bac738084f876ff07fe1dc08ee1c776a3be21def214747464bbed5dc181fc1df4c3ffc7724072e4f8eb4a383ff0ee0c1e1e07c21df18ee5076f413e18f041ff81ffe07d55dc18e6f83ff03ffc77ae0e5f039b039dc0e7ceeba0ffc3b8303fe039380eba0f0e078781f040f8407d407ef81fc00ff43bb65dca03b7963c084a804d784a3908560d5f435b21f6d0d600d6e038201be063c23ba41bada2c3c51e23f3e7732eec60ffc0fff03feaee0c3a041ff81ffe3bad1dbf8e7e83ff0ee0c1dbcb1e044d785c7408f28d8e4b8b06c88288216b50ffc04f2027801ea90f62b576031aa18d10c427cfe0ffc3b925dc183c3c0faa04f90a02b0cc83ff03ffc1cbe07360737839dc0e7c0e7e43a0032fc09f2edfe0ffc0fff03af21cb509b2056974651ede0ebbba329daa2eda476f2aac34f6f075ddbb343ff81ffe0724039e27bac421685661ce02c370251c17181d9f230f80c6a870443582f6382f6842d10dec8def435801ad00de2070a1daf87badce04ed64743885ab4f6f016742bce1912759234a303060159074f0c79e75123ad45d9d8e8c97592158707ff03ffc7690073c5ce0210a58664159076783b444315b0eb82a6857110c6886b41580a1bc02cf4191174aa11e618eec3ae1ffe10d84f6f07bad09b204d504d7013600e580e5e073701cf41cfe0710039921cc52b0e3b2742b20168cbdc43ffc75c8860a056701ce176363b1c463b818ac0c6895c556073b010c89051047ff81c212b2686b0036181c100c6aa3ea030c018840e68873344ef8ec09089c2042434421a250cc206630330034fc0cfc162e419d311411bd3afc435801bd82af6170f0b5b051047ff81b0c0de20704031a218d547d4062d030c0b0200c9207344399a16a113be048d057f811b908da883f02270e92522ae810a2f7085a402d6a9ea520cc062d1652055ec20be0b77431aa5e740c3c060d43222a6f460743ffc759e84d9026c0d4a83974e8c975923ac742f68e7016946c79e1ffc1d770e49051047ff8ea912ef005690567015900e580e5e039a839b81cfe0710039c21ce90e5cb52a4587812a06e8c84f2027801ccd0e68ba7b1d52a14140c88862c0ae2218d10d6806f018f32b019d33ba74828823ff81ffe0fef039183abc0f0407bc07cf81fa80e78b9c05b80a3f390eda84a805878dd1909e404f003d423d7d6aec0634431aa18b00c5cb0221ffc0fff028c8146c7464ba7e039201cf17380969102b33a4e8ebb815902c0ec2d60e1086b0038223ea82c6013e42b0e160c616b05224afd21b710dbc8dbe435801ad00d6a06f6037f01c200e0c0702614d0522436e21b750dbc8dbe435801ac80d6806b5037b01bf80e1006fd038301c08748c06354bce95be82d6a36390d9086b0035a058681bde578a08f28d8e587521ac02c0e5f8e0a2084d2049784a982d6a14892bf486de46df21ad00d6a07060381018d5613e06444315044f8adf41ff81ffc0fff03fd21fd90ad21cfa0b5a87fe07ff03ffc74388b6e05b7816e00c840643039301d700ff487f6439f21210743c07915849877903b74778c68621dba1ffc3a03429081478607e3a0d03fc01d600f0607bd03e801fac7380a10b482f967f83ff03ffc0908072d072f81cd81cde0e77073f21d00c4f4e3b872e039c05cc88e6a173660cbf1cf60e7dd0ef00f6e18fe878c87ff8e7c873de87501cf48e6f87ff81d1073d2397e63fa31ea43a339e983c083e7863fa3c7e0802b9cc5cf0a1034709639934215013e5cd9410050b5ab9cd429182938149e0529038d83a780ef207b503e701f481f5c040802da81e3962a80f8f42c631d198feb7829cdb0c79d6126078e1c258e64d3bd49047437c235b80d6c1296737f344e734d39911cd42e6cc63ce8cbf184981e38709639b473270771584987629426a0ca9cd584018200a118c734cb9911cd4232fc734e840902050c7f471741ff9cd0ce691ca0c3ff80f06c3ee0ffc39911cd003c3dc47463490a08047946c721b290d600d6e06bb81b4c0db806f103858e638447c3bdc63fa3c7a0b5a85b902dd31fe8200a16b57308384b08b3816a924f2b7f6024401228260c10050b5a852305270293c0a520b76038d83a780ef207b503e701f481f5c040802da81e3962a8058c18e78f8f8200a16b50ffc0ffe07ff812a0725a852305bb01c6c0e3a0e9e03a801de40f6a0f6e03e703e780fa087d547d703ebc081005b50737a32fc7260393742148e505727230ff0c69211e5111c84930282036391b1e86b0035901b380db806cd0257214890996253e08f28d8e4358035fc0d8606f102c6084ecacdc163008c25b8a0a2087685ba3213c00f5a85ed02c5a48284ef027bc6eb61da20ffc0ffe1c91a1c911c9e872b065f8dd9913de33100e2707fe07ff8e3fc720ab91403968397c0e6c0e77073f21d0064cc8fff04f78cc40397416b50ffc390642dd018540c2c064103b0816cc0c78063e03fea13e00bdac9027156c8761ffc07f803c181ef40fd6169142170ffe07ff828f82022b32e038421c290d6006b406bb81b380d660def065f01d600f0633200e79040143ff03ffc0b0c389e5c552e385081a07160787a1e281cbe8cbf715707fe1c6e81ff40faac876197e38cd438e81d401edc0f9e07d7811e51b1c86ca4358035b80de20dff0385817b491543ffc717688ef023c01c450e561f4346bba1af91afc86b0035a835b80dec0708037a01c0c217648aa1ffe38b4039681cd81cee07401bb399349c55a19000c8207611c570e2b03b8427bc085249e608c6cc427096e1421ffc0fff03fc01c900eb0078303de81f400fd6073c4ef18dd9c3b6ce1dc7136344e61f70fff1c47232fc7124871d03a803db81f3c388b1cdf0fff18fe81cc11c5ce1e60ffc07fd03eab1e58200a16b570f2852305270293c0a52071b074f01de40f6a07ce03e903eb81f5e040802da8c7543c74c7f40f28de06080285ad43ff03ff81ffe040d0244012240914071603a201de00f0207834787a1e28101e05b6072fa1dc5197e384b184983bdd0ec4842a027c811e51b1c86b006bb81b0c0de218d14447223790b54b80e455f1201901d8dc7c6e580751077bb70c9c22213e80e980eef07bb0768463fa1e2e707a8e9f03bd01ed80f9a1da118fe878d9c1b211200e84074b03aa8768463fa1d16080285ad5bc1a12140910048902450122c0e28074403bc01e000f02078503c48203c0b6c37f142c3066b0701e37f3023ca36391b1e86ca435801ac81adc06dc03788b37941b08dfe0385816ad0b548cae18a592789bf9811e51b1c8d8f436521ac00d640d6e06bb81b4c0db806f106ff835d80dac0dfe0385816a92454ac610220011196fec0c1e46570c0e82fe025fc20d8191209f234310ec5378803b8ac24c0ec4b7a0441f813e40b2637d8484a016a96fc2047946c721ac06592b37a08f28d8e4365295040d600d6e1097037fc0e16df3e0a20877d42b18df3513be0775482ea1ad00db2667e183cb7c220e137bd02d5a16a920cc37be45df062756f800c1e4657055850a0c143a0983064b09ed921e89ed922a8378a1bc90de686f4435801ac80d6806b5036a81c200da8070603810c54c313aa5420c05a347d0d2486610334034fc0d0016cb03b9ab17158c206040f16061088330164c08f28d8e46c7a1b290d6006b206b7035dc0da606f10c68a35d80dac070b0447216a92454ac61022022afc4a82212e183d378444f7810a42c8212ba66201d8a6efcde0608c6de022fc4ddfe2ec6778a6620c79e095032c01bbc21d34245633401d9d1da14200a112c0898376703a0a27bc085210d0023621b0d0d8a86b0035a81bd81b3e10bb3f4504636681040143ff03ffc081208ef023c01c450e4c0e4f581f85aecfa1cd214080287fe07ff03ffc6e983746420601d610ebc872d465f815a4407635b80ea307fe07ff03ffc0e2287245a188e4f82bd010050b5a87fe07ff03ffc6e668a4e052783db81f3c07d043eaa39bd0ad237351a9a0f8f82c5017b975741ff81ffc0fff1b95a1e0d1e1eb4311cbf0fff6e4307fe07ff813e06df437041b80adc506e3e371943f8239dd6e341f620ffc0fff03e121cd91ede968840770fff1b8781ff80fb685916e2307fe02f682f783edc3ffc6e14b70c039c22b38ff2c12102d1076860ffc0fff073f21f6d090816883bd307fe07ff0197998e41ff81ffc0fff07f721cf10fb2856841ff040142d6216b50ffc0ffe07ff8d6e00fea0fee43de81fac0e7896911a26a197842168aae02b18d9d061b83577094703d7d6d8284201b5aa14b00a56054007e72599051e285b2438221c191c1c85cc035801ad00d6a06ed037b01bf80e020d9f05bba12c509608b8f020721839107c041d025105aa4181c8cae0b090ffe19da83f3951e2b34d0382238390f5086b0035a8367c6ac012c211be851047ff04b5d0cc08662433221999199e8661033181994199c06680338833b80d100d1f035401a2c0cec0d0f0351876c06cec0fce5478acd340e088e0e43d421ac00d6a06f606cf812c50960848c04970d9fd08ca045a023aa140409c4b54202d6216b50b64861c42e608c0816ee8494307d051042d625db90a1204ea5b3ba16b80b9cc8226a8616b211beb3740a2108df4288216b11ffc360f5b25816241f9c852b19daa4b5d084006604331219910ccc8661033181994199c0671033e01a2c0d5606760687876c066ce845302280119409b40475518021424139c85d3049f218a1087605a051ad040042d6214cc08bc363b1911a7cc842b626254296014b40a56360b02d921019189e5ba211be85ac431b24b5d084604200330219890cc886664667a19840cc606650667019a019bc0671068f81a500cf4067c034581a700cec06ad068781a600d461db01abe811a12dd0856a0627831383b2a05b2463b211510a58059b05f7811e82ab43ff81ebeb57602c4b60a822eb28c820023ff81f9c852b1909815e818bc0632430c0d7386be433a7108f0d7d8080c853502a12347d0cc20674492708df4e95076a13e1611d611be8510431b219810cc486644333284a10cc2066303328333809000671068f81a640cf80686034101ab40d30046a4cd5815090ad60458023e811f80a68237e4eb9224fc0b320c7645ff87644e9dc18d91ffc083f096ba5ca00cc086644333219840cca0cce034c81ab40d30056b11bf215c50b320453063b21ea1193c59960ffc0fff1a9a01ff40ebc0f0f03e101f540fe007f9073f2c781090809af02540cd010ac41784427c032f82e3a357b441f84b5d084006604331219910ccc8661033181994199c0671068f819e80cf8068b034e019d81a1e06980ed80162c11be851043ff0d5f16b082ac307e7a14ad9ba41ff80a66357d07e7a15a8669a1d940f55052b66c707fe6af1058b03ff0d5bc0f62a3ea4382238390d6006b506af8367c251c43d60ffc057a19da83f3d51e28704470721ac00d6a0d5f06cf84a380960b34d03d52d5750cc09f690cc935411a090d5290ce286724339a19840cc60cce033a034380d1406960697034f80d580cef0348876c1a3fc16b13b94867443308347c0a84853402d9216f0b204100111be8d3f4350a78813cca0661033281168080c8671033b074a823ac3ffc197e343103968397c0e6c0e6f073b81cf40e80d4a21ffe30930e6134a242b105e110ac834a3425407c7409b005ed1a5b0ce401ffe35134350a1a8d3c4086650334019d8199e34bb69fb0fff1a83219910cca06761a860608439a43ffc3b9433970399a1ce9163ebdc61ffe34fc0b472347d0cc206740ed80d2ec08d4b3450e690fff0c1081cd12dac34f50ed80cd1423541001080285ac42d6a3ffc0ce8867543308198c1a3e068b1a63010190a5a322302a12ced40a64053402c581ce90b64b0dc1478a16f00b7c040e438221c151c1cb3c5035801ac80d6a0733437481bb40dec06fa03868367c669a8b7759eea20bc0c5a0b4e2cbd051042d6214d408b805424235214b00a2605b242e702e7c27543ffc3b6022f5039d22c7cc10419c50ce4867343308198c199c0660033a034380d1406960697034f81a7e06ac067781a4425ae1db0693f30932ef93340428f028fcc4f4100108028fff05570158c2d1c8bbe0f45843600e609f1d1a2801cd16914852d0295810190e748411058f8c37020743ffc644633a7039d21624c1041ff81ffc0fff03fd21fd968621cfa0b5887fe07ff03ffc68aa07c203f801fe41fdc8e7e58f0212100950334042b105e112d1c8bbe065f0d16c6446054259d3814d01f9e858902d92a3c50b780704470721ac00d6a0d5f0b200367ceb04100111be851042d6218d91ffccfde1ffe345018498d13968621cc20950343e689b0ffe66430fff032f017b4688a97841a1881cd81cee627a1ffc0fff03de81fac0e78a10b42b30fbf87ff02ab80ac6168e45df019786868b43103de81fada17c3ffc0e6c0e77685f048402b4b34082002237d0a2085ac431b23ff81ffe340f03fa81cf167ee05ac47ff0c88c0a84b3a7029a03f390b1205b2586e0a3c50b78128e0382238390d6006b50b2010ae8200210050a5a506e0b5ab401423ca36390d909851435801ad0169e0def0ae22c3a90c54161a16ef0400446fa14410b58863647ff0cd016688056919f0214b00a5a053e02d9210190b9a05ce024f011703d3604e94275213690a22050a0284831d90b44047542cd81565113e0a9e08f90fff19118ce9d9a8c1001080285ad47ff85b582bec040642968103908300419041782579091833c50399a125416ee862d0b2f217790b4c060817582b018288211446782851508d705ac4228877293e921d3a033a213890cc20d1f02a3215090b7a503e080085ac42958c84c672e33a70b6b0846d0ce886764330819941a3e0d2f673f040042d6219c50ce686610667034b80d22056b02a3215090a6a05340203216c90b7a76ba0a2086605094219840900045a0338846a846fa14411ffe083f096ba10800cc086624332219990cc206630332833380ce20d1f033d019f00d1606760687876c066a4852b19aa81cd166c6058b19b3a119408a60450026d011d5460085090312027390c68892e08578e0e846fa11a12ee8845a220b08df4288216b12290845e02342114c08a004da023aa8c01167e050902e7322282c588fa961b8cd3e1ffe073a458faac3870721ad4b8cc83690e088e0e435801ad41b3e04b1590a04b08f2b88df87ff03ffc0fea85690e7b07fe07ff0cc6d147c05200808a1c210e1486b0035a035dc0d9c06b306f78ccb8665487d0465f87d583ff03ff80ffa8cbf0ff10ffe07ff8cc79197e072403ac01e0c0e78b320184987908947059fc87441ff81ffc0cbe1fdd07fe07ff03ffc662007fd03ea81fe81fdc8e7e58f0226bd90ec3ff865fa3093078f81e300e8c0e2e03c881e3821b0079043ca01dc434b4058b082f84198640010b442bb04d802d6a3ffc658032e642dc816e80c2a0616032081cac0ec20740427c017b40c64870443832cad10d6006b406af81af4f6cc3ffc65b4871903a681de01edc07c0039b213e024a086dc48bf9eb382d6a3ffc65a88b6f02dc01c99949410050b5a8ffe19642293c0a52075003e8210206568858b5d750abf41b10ffe1961a1e0d09f005ed647732b442f686969085c3ff81ffe0722075701e041f3c07eb47ef01fd01cee968a427c1e7c8200a3ffc65548409020501c450e4c072b0fa1a13e0b5dc16b51ffc0fff19388ca5d0b7205ba030a8185818fe076102d9818f00c7c07f843a021fa509f00b1f63f705ad47ff8ca3916de05b803ae01cf909f005ed644105ed027c328b8f159e9b87ff0ca110ea007d043e5a2c7c63bc62c608028ffe193c2102c0896044c022681d61101c07544b7002c7d16c43ff81ffe327303c1883f439e4c9952c82757e1ffc0fff02b68c9700e5a0e5f073781cf10e7c0740027c017b40b5a858b13d4a419820be157b031681841217018d608028ffe19262102c0818075843ae01d8409f005ed0b700162c2fba973850dd21690f9f416b509f005ed191fa16e40b740615030b031fc0b66063c031f0c7e431943ff86464878343c30757d0d9c8d9e435801ad00e1006f303808162c91543ff8644087d043e98162c2af60634431aa18ac20cc06104324019110e1086b058d5215b471d288c049f09ce82d6a76850bea762a0ffc0fff072781d781e1e07c203f8039f9640ac796092a59021a7e86a14351a19840cca06680338819d8199e1db0096ba2f582d62158c2d58150609f01202094705c7421de11e60de2960642a3079458498c525884c17b40c6687044382a1c191c1c86b0035901ad00d6a0d5f036d81bf40dbc070106cf84a3888243ffc0e60b09363c531090ec7054d228707fe03c92c780626ac4260bd65a3e0ffc30930f2506f14379a1bd10d6006b4035a81c200e0c070263a130931884ac5501f1e9094639f2c44183f05ab42d521660167c04f918e122ef82af610644c58818d50d60064958d50400428821534209a07c942b18c59408f28d8e46c7a1b290d6006b206b7035dc1afe06c3036981b701bbc0dff038201b340dac0dfe0385848a90af418b102d201f2d425c059e58ac814ac183c86450324819340f5a894e02ff030390c668522431202bfc141e04c918a585b8908daa0d84223220fc089c08af425b0b185086604dc02460c5d90cc20660068701a2862ae84da0517813a1139e84ad4209819f9252e101a080085ac4334819f41a3e0694034c887a1082004ab482221559082a0b7e0203215c9629a199a0a2084f104ef83d390f5a847946c721ac00dd4070418aca1154b8e4b1a90c92b1660c6c86ac03571acb821510be85df0307d0c208634431aa1950854415ad199c1a62157e04cc181d05ad43ff03ffc626a8615030b019000c82072b03b081ff50e808cbf02c6013e424f2907646afa1ac00e0818ce0ffc0fff1893a10b811de04780388a1c540e380e4f439507d0d197e302846f907fe188fa4045197e070b43af01f080fe0445a0ffc0fff188c8c4610f8497e20e6d058c331107fe07ff8c43c0e5a685e08028d6f0361810b1105e11b60ffc058c1885a49d83af4480820ec62e20ffc0fff076f21db01d9c076803b801c4c0e8230180e5d10651aef0fff02418121039741ff81ffc0fff07f721fe00e48075803de81f400fd6073c43b6a120827b8309942b330cf823ca36391b1e86c8436521ac00d6406b406b7037fc0e080dfe06f7857110e16c29a1abe86b14359a1ad90d6006b2035a035b81bfe070406ff01c280df0c2920b1c04f91862011e51b1c86c8435801ad00d8606b308fd846e883b2357d0d6286b3435b21ac00d6406b406b7037fc0e080dfe038501be02168c29220ca0dff0382011e51b1e86c8436521ac80d680d6e06ff037bc2b88870b085a01911613e18d60c688635584f819112c34584e0b5a8648030f0183916ee86022d53058e027c849e520ec8d5f435815c1828821ff81ffc0fff0231813cc60768521028f028fc607e306303fa81fd81fdc8fef03fc01c8c1d5e075803c101e0c0f7807bd07cf81f400fd407eb039e211e51b1c86c8435801ad00e080def0c28a3ff80ac4056802b301f651f7e8425147503f392168058951e307fe07ff812100e58072d072f0397c0e6a07360737039bc1cec0e77039e81cf81cfc8e7f03a001c4008f28d8e436421ac00d68070406f7861450ac40ace0bc222d3c0e708425147501ce92168a3c61ffc0fff0388a1210392410050ffc0ffe07ff8c09d0812040a0477811e00e22872443930393d0e561d770f6f07d0d197e23e84b030d7783ff03ff81ffe3016438821c480e280718038d81c840e468725072721ca409b20cbf02b4a5578288218d90ffc0ffe07ff8bc880fea07f607f723fbc0ff00eaf03ac01e080f0607bc03de83e7c0fa007ea03f581cf13dd62f2442b1015a00acc07d947dfa1094594a28db07e7219780b122fa245df07a2d0bc00bbf069fa1a810d4286a24351a19840cc606650667019a00ce20688034601aa00cf40686034581aac0cec068206878333c3b602fc90c1f2134c55882f7103d4258795f7e0500024683d7d09b609bf55e9ad6a825b012c855882f7107ff01ea12c3cafbf07afabec17d7c100111be8510431b2a32908e00509022d0845151b48451031421944080c843911ff050d5ad5051047ff01e8109a42fa607afa13d85ad4850e2b2f0510546521420125e57a61ffc2f7303d4258115eee079a4ae5213d81ebeaf8603d0241910d6006f906ff81c102b0e105f02d6abe2c16ee86020add860e82de02fdc0c1c85fe0302156082002237d2fa017db0afaa24bc2c049db002380227c0cfa91b80467a198408b85a4a0a2084d30bf325f6d7b0c188813dcbdaa08f28d8e436421ac00d68070406f7af3a97b1a1ac00e0820da54ffa2f3c2b12a9ae0dec10b42af9040052e405d605ea6843b021d040553c84190c020325b2d091c052d044f11a582002237d0b589758179c81019321804350247014b42d969044433ea19f90a6806610331816c90d02066a034a817e008208556447b9d57885a20da82d6218d927b08498029a819f50a8686610296019b00d2c0d3f035281aa80b64841645ff0175508b8105843288629832f0561d085c1ff81ffe2eda42ca016540b2c0b2e059781d541d5c0eff03c083dd80f9a0f9e03f703f780fe087f303fa039dd197e0569026c85a290de286f24379a1bd10d6006b2035a01ad41abe06e8037b01b000dc206eb038301c085dea842503ec2162976e414410b5a858b176e01f6121680c1f43082bb7c0fcc8b0f165283ef93db40601079fa2ddd09a40bf703cca7435468e7a2e41b4045611b50aee894b0411d193410050b5a87fe07ff8baa50a460a4e0527814a41d3c075003bc81ed41edc07ce03e901f4c0faa8fae07d7810201cde8cbf02b48bab40b162eb107c7a928c0f96aca503e4a168c0b5486f1435801b040dda058042c0a3178231417b1757414140c46ae3a21782a3a107e042507c7a162885ec1ff81ffe2cdd427d013f009fa09fe03a581d341ddc077803db03ddc1efe07c003e121f140f8c063d063f01cd93dcc0cbf02b48162c5ce22c6a43dd21ac01abe06d5037b0b3801ede842505878b294489807b9573c0494113dc04f603d2a1eb15cf2079e4f9316028302ad6982a681b751b7e86b206b70377c0deab19e080285ad56b4217f85cb4883f021283dbd419485d60823a1bd91bdc86f8435801ac81adc0d770378837f80d6c088e4fab1068971f22ef8181e2e5103d2a42d113dc06f64b911250826e017b021688bcf07b7a1bd90d6006cb036981b7024a084f603d62b61c0f3c860503dca5f982b283cba5bb6adb242d6ab84c0f3c8605030101ee55c4a0f6f506524a591abe86b653dd81ac01adc05aa4372037fc0e0806f8030822ddd0b8c8d62080088df4f45a17801a7e86a04350a1a8d5ad406610331819940cd007ac4338819b40cec0ccf57ab05104262013485bfc0f6f4f45a34fd0d4086a156b5019840cc6066503d6219f40d0c06820284024bc095291a0098d05ad506524a59109e0d5f4358a1ad90d6006b206b701b700de20dff038201b080ddc0dfe037c049410b5685aa4308213d808c42de0060725aa40bb4063142ba058382d6a1804157e0b7745fba0d882882b6ed4194929646afa1ad90d600d6e036981b701bfe06f80928213d813dc07ac43d2ab6f109a416024284024bc0cfa8661034081a14419684c64437812c9096c836224361e7a1edead6a03d62b61c0f3c8605030101ee55b5a07a5506d227b80e0c942b24a1040142d6a13702fcc0f2e56cc82ddd0dec8dee437c21ac00d640d6e06bb81b580d6c040e421f013350830223a0b5a8bf70310018410e008701438121ac80d6806b5036001b500dd60706037a013050c62ad180b550510426905f6c2c0485080497876c00cfa8cfe4330819940cc00679034081a141a1c068a069f01a34098c84b256b7a1400091aa8c20f4a84da04f70aea50c4857ea09ec602610fe267a5a18ad6242f60307d41949e161bff0f6f42128b4d1177c0401485a22f3c0dec8dee46f7a1be10d6006b2035a035b80d9606d3036e01bc40dac06c8035b049410b5484f604f702cf80b4607ac43d2a5f85081c8411024b0130108662d3b03cf210f84cf4b1212bbe88ce02288119853c4843b45c105ad460fa37fd0e008701438121ac00d6406b4035a8357c0dda06f6037d01b000da806eb038301bd00b5685aa506d0b45416ee8bf70310013050c6285ca02bf011582bc410050c5a063142ba0103908028a7702c1a10742ef414411e5c84d3166f21ac01abe0d8e037b0b3801ede8425085a0307d0e008701438121c0d0d6406b4035a835b80d720706037a035f80b5485a30bf0a8fa841b407ac43d2a1400091a23380f4587ad12fccaa6856292233808cc29e245ff29df894b0411d06541bf1658410050b5a87fe07ff8b105090a04880244812280916074203a203bbc0ef4078003c281e181e1e878903c5016d00b6c0e5f4f71032fc0ad22cbb441f810941dee858a1251817b023148f7a0b160510525181df928742c6e03b92134c59482cab083281bc41bfe05ab460f2192cbefc15340bfc2ca342fea192c212816ae0ac6a3aa20ca1bf259382c8b483221ac00de205ab4326ac6a82d2018100c0605aa43b9a1bc50de486f4435801ac80d6a0daf037f01ae40d7c0702090eac578ab0a144120c886b006bf836b80de20dff02d5a18410c920bbe04570138c3a300774563a0140044be84530c23810d844a48bb62eb017d90ed808bd5161e05ec1def2c660260a141858ca054d06ef01bc40b3c16ae212884ba0d60070803222169084acb171181e06040260a141832243079099c85fc29450c5e027b0633860725aa4195e2c5214ea07758288258050a10092f033ea19840d0a098e443787948223458092fa0067d48af9dca831aa18d1187c428e0ffc0fff160da11200e86074c074f81d580eb6075c03af21d800ec2072d465f815a409b223e842f6042d10ea286f646f7a10940d6006b4037881c28583c1a5a160e21d4d163e056310c38754858787a3c3aa4867cf84c1ff81ffe2a1d0396039780e6a0e6e073b01cf40e7c0e7e473f81d00197e2bf6441f810940e708ace580b05ad461f81884f33c162820be157b08238a16d0a3a05ad53d4a18d5512c862d031581ac016ee87082f3d0fff15d322ef80b162bc7039c217803d168d3f435021a850d4686610331819940cd006710336819d8199e2bd042b105e1151d4073a5561a100111be8fff04f7013d80e6687344b15a29f9471c283c0c3886460a310fff11d2255ec0a3a09ae147881cc50e748b0f468f051042d6a3ffc159c23a4482f813400a3a04d504d701cc90e62aac3124101ce90e68892f13d4a18b416ee957b031aa18600c42073342800123408a604a948ab84e2828821420125e273e1ffe2b640399a162c1ffe2b8d42b102b382f088738547501ce90c4427f5485a22f3c0c1606f6435801c100e1829ff5535a14140b3a193a20be0400428823ffc4aae90b4026a826b80e6487314bac05f643b602482039a21420125e1602433ea19f90cc206630340834380d14066a067781a1009b409ce422d0117020c684064f2101408113c048e0b46210410aa28bfa1ffe2b49039c22b381ffe058a082f8411c50b6851d026a826b80e6487314be804e852eb0067e4bec8198c19de2b4d1561873a822988bb542288436443b051047ff814f454c22a6342b18a3a80e74858b12abaa99d09c82ab242400116855e62b2f45e78188027b604794322236390c5606b00382063195358abd0563885a609ed811e520c8864446c7a1b210d6006b2035a037fc0e080e1f06f7857410c101966080285ad47ff8abec21680b7742e60a77c0e6486021581a1ac00de205a842d2019110e12870a435901ad01bec06b30207229dc094c177a0e100e1e2c950704438321ac00d6807080379aaf5837b237bd0d6006b4037881c28243c16a20a34aa8a187c059d15670ab6455da851c2b8d2ae60318a42d10c1606f6432721ac0386416b51ffe07044382a1ac00d6406f6038682ddd0c9c85cc02fe0a770398c16b50a9a062d05bba1bd90d6006e0037501bc40b50857e4acf05bc05e782fd85588064e4386a1ac80e0a063143122ac2828e055ed478c1c350e1c86b2035a01bc80e0006ec02d4218390afc05fe0577a550d089c0661033888cf8bb0aa78854d0183e5553a30f80b3a050602fe0193920ca1c325542851a1551216f0179eaa5254d6571a552c8bcf085a2182454d60dee46f7a1ac80d680e1f0385164a9540a16f00c400bf71308218900c560644438421ac00df20dff0307217f82a868661033e8347c2a9229eb11f9a4028200aa9ac54e685a61308211e50ae80d8f435901b080ddc058042c1210782314419108f286b0036521bc41adc05a84385921e82d6a18b40c56799e51e65f9a1ffe0734462f013d8ae343ffc2f087c7a08008510431b23ff81ffe04d0026a826b80e648731506a85f400a0013a1424685d600cfa867e467f25f640cc206630332876c00cd80679034081a141a7c068403468a8c045da889f02288418d3b3a8406518482c3808cc0498021c010590a30898e447fa14d40ca0168608008510431b23ff80a10092f0b9b2146148048b0e02288119853c484064fc8210e02bf00c9f02d088ff83ff0a2dd0ac40acf0b4425de00aca178442b4810940ff807fd03ae83c380f8207d403fc81fe80b160cbe146d8a3a81f9ea92545df0a72d0b4805a614e98a7f4ab0c27b80c4418ce0ffc0c3e14fc01ea913dc956209b8106502a6835fc0dc006ea038201c300c66851c0b90014c008ac15e6080085ac42480247c0b6486a350a2a19a008b8419e08cc1f9e424d29c18288213482fa0a7620a2084d30e8c05f99119e892f021d811448fb413d8275c16b50c5a0c5f02bf0a5390b880576483286ea94e4a167547a41ff8537607aa44f70188827b606444315a558846fa1441113e290f08eb070943590dfe82d6aa5450b7805c302e1017145366862b2ac304004200a14410ffc295b083221ac00da606f10382016a10c668598028d0147009ec047943d8a363d0d9086ca435901ad01adc0dfe070f81acc0e160644464f019650bfc171b426205f98307c84c34219810390822297d422887e79080c91c50284811680cc0866243308198c0cfa068b148304ab82882a59c52e686610334833b82ad0101f42408140423e416b11ffc0fff033701a581a7c0d3f0aa1a10f00b4405b242e9055d8200214410b588480022d0233d428a067142d921984093606602359051b028e813500c668704435801bf80e100e1e0b8d966c82d6aa539175ca5260b5a8b7745efa1bd90d6037de0b5aa935483221ac00de20df70382016a117be857402eb011e50c668d8f4365214680d640d6e070f81c2cb36416b5525886b0037101bb40dec058045bba29dc89ec16b51bee0bdf45d7811e50b009d731b1f05ad5482a16980b3a047946c72363d0d9086ca435801ac80d680d6e038201bb81c3e0def03858a3c50c88851a0315a8e9833a219d50cc20663033e81a2c095884ab4289013744e7455ec41b413db147b818c5212805a842bf011e51b1c86b006bf81ba808ac2bbe187c064442d2042502d441234125e900a0b5a8634431aa18b40c560c3e03101e678587a187832ca18c50c40057405bba17682c04a32908e0045a108a21144238a0406421c84168587217c8274213a909b48451238b08df4288219890cc886630332819e80cec1db0023aa142408b423fe080088df4f45a29fc1a7e86a14351a19840cca06680334819d8199e0475444f8851508b80406421a2219865f016b50ffc268c14550a2910b0c289c430a818580ffa87dd426ca85783ff01e101e1c8788077b2136542741ff85104883f144ea1ff50fba84d950ab058b03ff0a24c510607db543a21474ef4c16b50dc8070450f507fe144781f6d0fb4561e0ffc288403fd288882882142c08b6043b11ff105f02d6a17980bd42dde09b2a17209b2a1860ffc286045df0a1a90a3a04d903eda162943a415250a948635431a217200bb82dde24041296118e016a920ba957b035a018d10dcc0afe0a9307fe143301f6d0b2277a60b5aa861430a8185850ae1f7640728fa2509884d914282a1684072a13a208e8fa20b5a8615030b0a14d109e05ec02c89de88200a17b00b2255ea0fba07da4aaf23e8482f904783ff01ff00ffa075d03e081f501fbe07f903fd01f6d0b5a8591141e217980bd4105f16ef0400428821ff84de89f6313c589fd108b6045e03d8a13d850100fcf5226097083f4228004b6589a68080c87a14297014344f7605ab42cc0a0280f54a81b0235a1454145c18474fa305ac431b219c50ce486610331819d019ee069a0354841e909408573421a016b80c3a8c8f3c951365048f9eaf82d6a55ec0c6a8634461f018800c58062e3ccf04004288291304b8404ac4255a1019145c0514040f07928efbc55ed06d410010a2087fe0f1589ea10ce286724339a5f400cc20663066701e850cc00674067b834380d14069b0344833fc09a8040653dd816a9167c27d013c889e70095887aa43d8a746809a6050d1384079c8288216b14f7c05b2425021244095a851413e121144137c84e242730186cfe9c1ff80f5484da04f727b382d62174c0ba815f6080286f1437a21ac00d6a0d5f035f04a58810c237d0b58849b02d922978092224dd023aa8c010c48157b0c6904004288211a908d297d30517012043b60901f433a2207c0cc28bca0a2086714339a1984199c0d0e0345033fc09b404ac428909ce820027c6c080c891f022885d0c255c10010ffc0402022e878ac4e8a0fcf42b5055ec41b407aa4f8d89de40f4284d413ae09d584eee1ec62fa017d93c3505ac53b5a313c0b6484900255a19f519fe86610667019d00ce6772a0a20a7614338a19cd0cc20cce0345033fc09d4851209591ec70ee5215f10cea86630d3905ad427b014340c6a86344310274882d6216b50ffc0498024d012700f4287b142d9213d80a1a05bc031aa18d10c58062e0b7a8b77828821ff8489813d803d0a13504e62046a4234a28b83b6084530256274a40f54849a03ce227b80a081e2d0f6307fe0338a19c90cc20663068701a280d3606a5035601a244e2e849a1178a1ec509b61631027b014340f38a70744ff814100f548453024809be828821ff8095884ab4269814480a28079c537c81ec509b604f6028689c100f5485040291278cd3c2c1b720b5886364f18212400c3405b2463b214e00c4a057d432905d582d62273909d484da462791e68288216b10c6c87fe134883f3d489826d0524101ec508b8049a0f15878803c5204ac4255a15ac145c05120235219c50cc20d0e034501ab009d489ce426d2137808a6049002b8216c90b32062618ed04004200a9af90ce286610330010190a5c1e7342cc016ad0de286f3435801ad01abe06e6094b11ab8200214410c6ca69f433a219d50cec86610331819940d3206a80338019901a5e0406508f015ac0a5c045202b8a11ad08d28adf4517022fd191c04ad4256292a8092218760ffc1db0117aa11a9490884a20ffc04d0026b01350095a84ac43ce21e85093280fe316286f143580357c252c8c76080087fe029e810944c6e84d0028e8135809a804d903fe01ff40eba0f0e03e081f501fbe07f903fd01e710f42a663133485f402eb017360bec876c045ea046b4f6c255ec335604064228978a83ff02ef83d16858b11a3890f87e7c1ff80b0c0b0f07e7a62c50de286f3435801ad00e1007061329a2ef80c688635431596678bac05f64482a0400446fa1441080c990c0296810d4091c16cb433ea19f90cc20663068701a280cd4041042330227808a204754bc5213680a16092f139d07fe131921e101e1c87884aaf2556531721f440fac955e4c56861107fba5579314217c01fec955e4c48875a075fa55782b19b1e82d6a972d177c1e8b469fa1a850d4686610332819a00ce20d1f033b0333c4c1e85860b4988c650c2a06160abd863182002237d0a2085ad52f8810190a5a1d2a12e6a11cc08e80480108f078812c56046b52e92116045ce1d1a02b1815090a641693118ca18540c2c06324ec7a8b983824100111be85104cd58973508e20472024085b583b321e20517a811ad3a3404140227097490ac6054242950976c2d268fa20b5a8615030b030b80fd28b1f031a215e1211c1c163e10231943f4a1f91163e66b22104104b463325c647bf01f112abc144109a664ca4b8687ed03f9255782c5a5c0833027c65094410014b1084020b49816b5499c2557430a81858185c0c2f03f22158c4b488b0f03f4a11e51b1c86b006bf81b800dd40dff0382048840c66857844f70456846fa14412ec297c90b57a506408e00480068fa1a450d249d4c0330833380cd00674033981a002c56046a4255a11e50f66845804970363d09dc86b20db1255f427205a4c4aae840142d6a18584acc8b0f084a016a90b46047946c72363d0d6006b206bb837fc0d8406e30377095b14adc841a020e1d8f88d181188ec7c1005111c9113441781064ec7c14c02bb495882e6c07e4523207a382002158c3cf457a20b5a969312aba18540c2c07b3427b055ec319c561d1f441ff80ff807fd03ae81f040fa80fdf03fc81fe80b16252345df09294080087fe1240894e4080c99ac03f12158ca0cc36390d9486b006b701bc40e1605ab4fa005aa8296814410ffc157b126701f890ac617614b57a860028320480068fa1a450cc20cce033a019cc08d6962b022887468bc5410010ffc24a85255894653d169e20521f0104c3d103f3e4a0aa4804330819c41a3e250e124081001080c86644332a4ae8200216b10a5a081f02488151108d685d40fc61db08200216b10ffc24b64201014b449b8a15b08a4015110fc485d4126e893d03d461eaf480b9eb1828821ff808bc092f03d0a21fc48c48b3e1273a19840ce2067d0f59046a846fa14411ffe066e033a019e4087a1db0023aa142447fc10d0e9fc1ff82af624c01264a19840ce824ce03f12158c2d5e869151f5033382e5c1ec6080285a302d5291893cb868160a2087fe033e8347c095a919e42690158c48ca1e860b5886604331219840cc60d1f068f01511233c85d42bc124810200210190cc086644330819940ce206760ed80921823541ff9252c247c092047160ffc245f525122c3c1f9e9094316307fe1240219840ce2067d124927a2d0d4286a3521f019940cd00fcf433b0333c3b608bd6080085104256228b808d4846b440f89204080c86644332819d80ffc1ed8422d01ec52af68faa08227c0e080087fe0330019d01a7e1db00f45891c01f9e98b14379a1ad00e0c20da03d52247d20b41ff80a56244c117aa5b2c0ce687a1466701a440a8c856303f1221fc0b4605aa4378a5e5cd02c1ff848b8244a1f9f0510458789130095284ab451707a2d1a7e86a14351a19840cca06680338819d8199e8bd60cfa9dbf45f907fe1217090f83d1604ab433ea33fd0cc20cce0330019d00ce690d20ffc0d3f4350a1a8d0cc206650334019c40cec0ccf0c58a58ac0de687b1435a01c191f541ff8316286f3435a01c1841b423ea03d521ec548442402453fa414820021144483604ab433ea19840cc0905a08009e8b4351a19a0199e0406420891e582002237d48049e8b469fa1a850d46a1454330819940cd0045c022d019a40cec0ccf0203246e423ac100111be84ab433ea33fd0cc20cce0330019d00ce61db0108a2233d08e0045c237505104338819f40d1004ad451701450119e84e5137d04f6062f063487ff88f644748871503a1839790908058b119c862c420c886b006ff818413f14307e080085ac47ff814900a4a0526038d01c700e9c0e9f03da01f301cdc84840ef503e39475423c402c588ce445e68f020a2089de027987788767c237d474a84250d2d01f210ac60542468fa1a410d2286610331833380ce80696034a819cc3b601b7902a9a11ad08f411d60b0c233911d2a2c3c31621f2a24ec3b3e080088df47ff88e31085c085e042f81c410e2404840ef501c790b16233902d5a16a90b300b3e0c5886968239c9e7d20c905630299854287ff88df10e540ebe03b0039fd09081dea03ee2162c46fa9e5545878854c3f4414ac56f449d876fc3ffc4632072c039681cd41cec073d038888dc913bc627a1ffe236d0398a83d423cc163039741441096c04d346cf05ad42a682e3829843ffc4650073a42c5884081ffe234411aaa8ce40b54a34d4bafa3ffc161e234f0e710b8e0318a2bf854743ffc3268a3470f9ba8ce40b5485a40e960479883221ac00df80dff03820847c30841a853c4086654297083f119e87e681ffe07384f9ba4220b1743ffc3f340738458799348fa9a1518200234fd0d4286a34330819940cd0067d034181a08199e04a944978126809661e35080d0b1f108121538378a1bcd0de886b0035a01ad40dec06e603811f928c58a1bcd0d6806e63fdd040142882121042ec214c42240112c0898044d03a601d580eb6080e10bc213cc0b168b960a20863642860142c18ec84b302fc896f821b0166c23e414410a1213a20a20850208f9067d467fa1984199c0660033a019cc08d68450423705980b57067d095b040042d6219801a7e743e0a2093a14246814000cfa935a0cfd0466422106b00ddb21db5163a15b434b4215145b104004288210193f3c866242848198c0cf423fe43661ebf0f47a1c210e1286b0035901b801bfe06e3037704884234605784ec6218800c60564e0b5885ad43ff01d51161e1f0943a8a696842a205ab42d52166043748b3e02d2037fd0e0087014381a1ac00d6406b406b701ae80d9806d1036a81bd80dfc0708035c81b500dcc070606bf019110c8a064d03248192c0c628635431202bf818bc062d028d027b80a928a8e43a52253816ee8748441f814a80b9405bc0229887910bfc16a942620894444b4225f1139a19840ce20cee034a0353c43d0a21d42fd019d50cec8555433181994155e06a60350847682d9410010a2085ac431b219801a7e06a5035601ab80b648c76424d847690a1406534537828bc080c84ac448f91a582882134c2742848d028011c08288210cc09860e8e4269874602e9404360e94a1148288288e81d1c84d302468140044808435021b047140952867d467fa1984199c06740339a114910c247000cc204a94334888648e2c10010b5887fe025b0130d086621fc510c219840cd20671067701a501a9c0d4f02f0a17e8173e0b9e02aaa15604432221d433aa19d90cc60665033681990ae9c14413b60211442809e53848f841082002237d0a2085ac431b219800ce8068a069f81ab00d5c1db002d9231d9173e050a0329a13a90a2c045a022e011d5080c9e53448f819e1082086650cd7051042d6218d91ffe21e84330819b80d140696069f81ab00b648c7645cf82e780a14055d42752116808b810f20ffc069406a7817e82ab48781098684c14220940882a6821b809680446426704408d2d01d4d433e075150a8816ad0b54859802bd016904366856d10dd237fd0e0286b0035a01c200dcc07060322219240c628635457f0317813dc0a8e42a4a1d290e90852a041f9f1782a681841183e864b10b02167942521c220b5a87544f5f87a3d0e108709438521ac00d6406b406ff81bb81bde061050d082ddd0b8c0a5f0af1053a03169d8c8288210940ac6217c10c381d514318074a50c7078803d1614190b8625ab5090006914b21046a822d01171076413d818bc16e00ae225598f47c14ac43008bbf02f007a2d2c5885353d1114190b86215192c8a847a3ec6215b029987a2c2a2c1d0533de49da3e868d77435e21af51afc9f4e0f2381ac00d6406b406b701bd80dfc0708037e81c180e060610460fa5e7425a816a942bd05ab483885aa82c5863183082851860fc347d0d2286610667019800ce806730ed821158d2d062c50de886b5038101841427c307e20cc852a0cec843a0c208c1f42c58425031627e2a1a7e86a14330819940ce206760ed808cf8378a84e90d60840627b67a3e0de286f24379a1ac00d6406b4037b01bf80e1006fd038304b51066c15340b56864b02cf241910d60377a11be86604332219840cca0671033b076c02dec11d62f3a18d6080085104240211782002237d3b6004754235a66ace9847d942004237d3b600475422d08cf820027994fc3c237d3e681f543d1107fe07ff03ffc0fec0fee439201d600e78a0fd428f189e837b01c2106e43ff840761f66080291144fffa20b808f28d8e507a81ac106c436390d9086ca435801ad01adc0dff06f781c2d06e45d853d168d3f435021a850d469e2043308198c0cca06680338819c00cec0ccf0b1588bf830827e1860fc27b80c4418d60a9a06b806bb9799835621ab50cc20665033e819900d421e8b2d9716a90bce863188c985108200a3ff83ffe84fc027e813f813fc071803a583bb80f6c07bd47bf81f1418fc078c5038a82ad163c1fec0207229d80a9286e6435a01af40e02088e460fa21bc0bfc828640f60c1f42ff0829840a2223a0802886f1050810390b147fb2080084014288216b10822041c043f010f80834041b0fbaa1e790d6004d206d781bf8181c96a902e6013b80f5889df049781420131c86854343219840cc6067d033101a80080c85b24248812a5084405913289040146ffa1c0d40aa86b006b70357c1afc040e420e088e8200a16b50a9a061046ffa1c010e028703435801ac80d680d6e06af81ae40da806e10373035f8081c888f44472107010dc854942a421305163c05ca0a6305ad42a681c0140901c0608028d77502621ac014ec45460b5a854d035e21af50d6406b4037081b980a908b8e0a630510424681400271410010b58891e0247108a82f7080d10eb8107f46ffa1ac01b1c59de1ffc0fff10098802d0e9a077803dea1cd90908042b0200a15340b141fec0207229d80a9286e54373237390d6406b406b701ae40d7a070103680223d111c861044372106c12fc257e1ffc0fff03c081fad1cee8484021587e14b4543ff81ffe1fe503ac01e0c0e78842b0ed0a147808f28d8e4fe686c882a6811e51b1c86c8436521ac00d680d6e035c035dc1bfe0def03858223d0c208c1f4fc3086e82a4a46a8200c357d0d6c86b006b701b901bfe06f83f25040142d6a3ffc3fb68488024481d101cbe842b0b20895f8200a3ffc3f48880e0396a121008561f853fa5056a15ef058a0fe427a3d0e109f970e1506b0035a01b381bfe0def3f4505ad42a68162823141eb902d5a16a90b4810854325819340c208dff438021c050e0686b0035901ad01adc06ba035c81b500dc20d9e0373035f80a94888f4447214c510dc844042e50257d099013063f3492023ed71f7a0c210464023281140efbc100111be889f0228901982c50419120ba86b0035a01b901bfe0def030824b4860fc10010cc0068a08ba0406833b2439c2d9416ad0b54864b3c630451080d11970b5b06f14379a1bd10d6006b4035a81bd80dcc070203082743860fc16b5096084b14e9782e3c5bbc16b50a9a06e00372037fc0a908549430822e38163c14c608028428081d06610332819c40cec772a08d49eb12d890400469fa1a850d469e204330819940cd0045d0338819d8199e1eb1080d05a302c505aa822c84758378a1bd10d6006b503811e6986bba35f90d600d6e03819e69834421a250cc20663033a019c8f1b4100508620432088d059d3e39062e16ef0dff4380a1ac00d680708038305bdc32243ffc0e709f243623051042811e4b8288234fd0d4286a34f91a19840cca06680240819c40cec0ccf3d6f1e8b4f329e888f2a9e8b846fa1a853c408665022d91608d2d07398254175e82d28644833025db90cc206712fa704530f87a19841a5c1e7342b5811703c522b7e0ce206990ee522b7d0cec96aa0ad71a5a0ea7107f43f0a1c090b1605a33cbd07fe03fe8393c0ebc0f0f03e101f540fe007fa02c587bdc3d901f8a11be8563029a8596d0a8a8470068fa1a450cc20cce033a019ccf6c41ff81ffc0fff07f72136439e41ff81ffe07c2426c873683ff03ffc1e1e84d91cbf07fe07ff81c4509b2393e10fe5cee251c412211be87fe0ed8041e908d6847a047b0792808f28fcf46c721b290d600d6e037881c2cf47c168c8c7410010a208414020a811a9145c1db048d884ac837521bad0d6006b2038401bc8f47c168c2eb416aa08009eb1087884068e9e8f2e89471176851704ad846fa74a8e8f4237d3d461d2a0be9811d50ce886754bec819840cc6067d033e1e9c8338a19cd2fa006610667033dc19fe04a00957052c0295858dd3ca2856a03308788d0ce2069c4878a198c0cea76c20b1005ab42d52167490f416b1177e05e00b650400469fa1a850d4686610332819a00ce206760667876c0e98c1ac0f2c41bc53afa1bce0ac6141902b185ab52ec286914b2119ab8200219800ce80d2e0203276c00ad604520235a77b056fc1bd80e1045720c88973c16ef0d3f4350a19840cca0671033b076c0eccc1ad40de816aa105c040e4216a5e606afc37fcf2b45b58ee2c17f860fc16b10b6078520b3411f20a9a21ba0b588d2e034d834fc0b64856a3c47043602882120408a078fa0b5a8d7746bf21ac01adc78e6080088df421a810d880cc166808d6847c43392198c677c1bd80e10070323331db008d7048e021a896e881401434291432b8842c114c08d2929009c1050d3c3305fc0c890d2e4f0f0d2f834ca1a690cc20663033a019c8f0d416b10b9c0b9e0af90d3f4350a19840cca0671033b076c0235414890db8902843580357c94b416b10c6c87fe07ff03ffc0b62061103090184c0c280c6f031c01ca00e54076003c481f141f5c07f307fb81ff11fde8e7f465f8121009b205690ef3077a83ee4100111be845d022d811d50ce886764330819940ce206643a6306724331869a82c50779c23c211e624044a5a3bc20edf427c9de28214916a82c9927b82882777509e61da10f2704004ed081e4d084a189e427b027b80f6487ab4edf077103b948675433b2198c0cca068b0332076c82034237d3b60046b42352227c08b411d6123e04510270a11ad0d10915f3b6104004338a19c90cc20663033001a280d121db202032247c08a2138608b8049a09d308df4c9285108229015c50d3486630339074a811be85104229011ad0ae284800b218699827c075fc2f1c128e25a304004330019d0080c88df4cd5811ad113e11d60a66045e057b22cfcbb74144109a25a160b5a8c2e0eac07e987ff0756c3ac418411bfe87014381a1ac00d680d6e06af836781afc128e21d10dff4380a1ac00d680d5f037b03678251c43e60ffc0fff0388a15a4727c1ac837743ff81ffe072403ac01e0c0fa0073c43d023d7d0942050d0276a36bd0db086b0035901b380d62128e0961040142d6a12200912257a0802844d03aa216202c1c14411ffc066a034201a540d3c04104b462155908a405030b390400446fa14411a3e86914330833380cc0067403398101908ea881f2569089e0bae1d2a82882134ce86c12c84c7c14411a7e86a14330819940ce206760235a1200831c11ad08a4101a0b5a85d802ed8c1f86c721ac0e8ec5f90288410010b588674433b219840cca067d033201a84095896313a1f17d308eb06f106ff847642d5c27b809ec1e92080085ac4338a19cd0cc20cce0330034fc19fe6042210616ca0b144b4a3a0a1cff43aa83bfc1eec07cd03f701fccd88c13e80e960eee03db03dfc0f8a6c46080088df42d626fa9155c1ce342020101408900449022501d640eb40ebe0234a19c50ce686610667034fc19fe04ac49d0858c41d1e85b2424d871743a4c10010b589cd64292014941d3e07d102a221a490cd0068009d086f003d34100111be85ac4e12872c9090c090f03bb03bf808060b5f0256a19f50cfc8cff4340219840cc60cce0334019d00d1c0684033981a48396a04754be9814e40a8a8544454f8154025c41441086c050212dd08df42d6218d9388a1ca20e4fa10d4091c04ad433f2198c0d0804b844b7217c413ec6c460c6c863a03f61b1182002237d0c6c9c7c44fb01ef808e204730c9906409390c05444296014ac153e05500e2726c740cc204ac4330019d01a7e0406424e10568e41812b12c6271020cfa867e43308198c2e9e868402fc106b8200216b10c6c9b1142f8017c40eb60b5e0e36271000958867d4330819800ce81c00080d04004e27219840cc006740203271710ce68cce067f812b12742049a03d4a1ec109e8627a080088df4288266ac08ea84360281012040972846a43422104c0cc6067e09590cde033881a0c1a3e054542a2215400a561ba2097308df42d6218d913ee05f436230400446fa14410b58863642ea010543218040642d9241400cc086624332217c40be806610331819940ce20683068f019d80a7297d3023aa10d8c91416b10c6c8fff02d8831bc0c70076007fb839fd37ec1bc40200219800ce804064e01012b1274213d80497012680f5687a243d9213d00c0a087f02868267d0daa86b0036e01bf01bfe17470a450cff46671bee82002237d0a208414020a812b119fe8cce0339866acde541238095a867d467fa1984199c0660033a019cc2c5607b2427b189e82d6218d9377e85b002d8831bc0c700ebe03b003fdc0fc685630ded246792d4c91c11a3f0400446fa144137900545468fa1a450d2486610667019a00cc00674033981a003250101a08ea848108d50400429a810190cc08661033e84e840f5689ee313d040042d626cd0372a1b9d433ea19f919fe868043308198c199c066803300337c0d080673034906e790ac6180b42a324678090c090f029586e8812de855212dd0510428a814000a046c4a0ef86d1a080085ac4256212b527421631048701238db9c100111be851042d6214900a4a052603da01f300f90854442b18347d0d20869143308198c199c0674034b01a540ce61b79023aa10d809020553447b846b846fa14410900046a423e823f82ad410010a2085ac431b26d190ac6181b4b50817c40be405f302fa018e418dc1b4e420a810190cc0866443308199419bc067103418347c0d3a067602a3214ac36a684360c92105c828823ff8368684b94281059c8200215151a3e8661033001a58080c84120ab707b803f001f78c35410010b58863642ea01054080c990c0330216c90cc205f102f981f810d2805630aa90400446fa16b1080804050224811280eb207524234a158c0ce286734330833381a7e0cff0348812b12c62054542ea05b2829985458288219f919fe866306670337c0d080673025ca14540a00045408d704004c7b064c8350e1a634201014b408480435024701511095a8532033ea19f919fe86610331833380ce80685034701a4c0d5806ae033501a540d3c06a4033981041089c1aef02c59aca83ff05d28113c04510d6fa16500f000f7703e701fb41fbe87de47a7a1f950b4609ee2e7508df4288216b10c6c854b0d49811d50a72848002ea017400ba4046a423e823f808fc098e08e0214580a06065318ed04014288216b11ffe054d0ca20699c30d4854b0d49814e50b4605d402e8016a90de286f3437a21ac00d6806b506af836381b9e06e8037b01c200d8807020d4f210340f020786072fa1d890a9804f902b025e6d10de087f023081dcd23241dd63536875007cf047983ff06629352a076c03b70661076f4118009f211b611be85ac431b23ff80a6c192102d9217e00b828555447b832382ce410010a208d3f435021a8532188661033181994082204210338819f40d06068b0341012b127b004150209812cc0a888545429582a7c0aa004b9428a811a833fc1a670cd5186a83ff03ffc0f0007ce319b07fe0d28216500f000f7703e701fb41fbe87de42c58168c0b5486f1437a21ac00d6a06f6038401c08cc243ffc346a19020d1fa20fc348c98db02c586510342a684e1ffe076203b401cb90e82076942c59a3682d6215190a8a852c02d925d3d0ba80661033e84ac8d02904c83ff067fd107e04250b17219810cc886610332819f40d06068202c5865103440076c03b101da00edc0ede43a098ab8d0f06854d0ec3ffcd0b41ff81ffe19460cc4062e00e7c19331cfd074431b30fff03a818d48ca3066203412904d4378a1bd10d6006b506af81af8c9bc1ff81ffe0739493b07e28378a1bd10d6006b506af81af8824467f0c354164c163e1daa08009983433ea33fd0cc20cce0330019d00d1406730203210440b1667ba0b181d06080088df4288216b13354981d0cd5811d50902046a4235a11600828044e02280227c0a88852a0296016c90b9819af0200a16b50b4605aa4378a1bc90de886f5435801ac80d6a0d6e06c701bb40dec0708037581c081b7e19b20cda86701149e05290b0304794200a16b50ffc044d03ae01d790ea8857845bba170c8ae41e9524a084f40f590595059702bb83f341d100ef0078102d19095894905108ca20168c0b5486f143580357c1b1c06e80376866743290662a08c20c5e09d904014288216b51ffe0a4f0294014a41cde876842b0216010b02993d443f8189008b0049a079f2142027541005328c103a0ffc0fff03f8249d873bc42d08ae410010a2085ac431b24e842c6204ac4b00816c9093205d4024e0174c0ba205444203214ac153e05500330219890cc8866103318199419bc06710341835780d0406ad0259812e50a2a05160288814080a060454063b211ac0ca68b3e02c5816a90de286b006c70651008028fff0ca406535081865161ffe047947cf039dd25061db20e88078108f30fff0c5a072d83ff03ffc0ef00f6e03e121cd924ec3b3a080285ad4527814a40f5a84610b0307fe07ff84120c6241cb909f2627a080085ac468fa1a490cc206680330034fc0d00162e302104ac4209811a90900648e08a84ad2090211d60a0412e60b588424021a812380a8884ad429b019f50cfc85b243308198c0bf00693033501a540d4805c142a5810410adc155608008d3f4351a19840cd0067d0667858b8080c848e095b040042d6210940a8c8545429605d3d0cc2067d025621750082a5a5a0ffc0fff0c0da20fc084a04240b17219810cc886610332819f40d0606820c6f216300ed80ece03b703b790e5c874103b101da0c56c3ffc31ae18ca43a201de00f0218d21cbf0fff03a803db81f3c0e6f4832815340d700d770437088f87efa39d924ec1dae0ffc0fff0c6081cb40e6c0e77039f039f92ec0627a0ffc18b40c5e21fc124ec1db20ffc18b703e103b7909f249e624ec0ece03b718ad83ff01d7924ec1d060b5485a402d5a1674ab0c162c24ec189e4288213d813dc076643b2a12340a0004aa449784715096605f812df185108f30400446fa14410b5887fe07ff03ffc3088186a079781dc81c5e079a4398a1e710f3a0798424201364197e05630a0c8602d1a3e8691434921984199c0668033a033dc0d2c0d3f033981a002d9617e74b1585d850900046a4235a116411fc047d02032207c095684a042ea017442aec14410ffc0ffe07ff8134c30360e3f03a981df40f9207e407df01ee41f7e87e1039ca1f89090804d9065f860e10a38181c4c0e860843d7436390d9086ca435801ad01adc0dff0382037bc0e164556086a048e08e004ad828823ff8307c84d30c0d85e107dfc1ff81ffc0fff03cd21cc50ad21e72306c0e2f3011051043ff03ff81ffe04d30c0d838fc0ea6077d03e481f901f7c07b907dfa1f840e7287e24c0e260740f5c84f602c5841750d680c5e2b8917342c0317e20ed3040042d62158c2832180b468fa1a490cc20668069f81a002c6204ac4256a16c9091c420e080092dd233f0c5e2bf507fe07ff03ffc1e5e077203cd21cc50f38879d03cc21e6c0ac614190bf3a5ab51a3e8691434921984199c0668033a034fc0ce606800b1585b2c0f2c8795427b031780b16050d2bf517e20ec9150b42fc1578824090f2836e052282c6127687df01ee423cc16b50a9a42362dc0058b0b5706764ae8819d10cec86610332819f40d425b2e0a208480022d846a8338a19cd0cc20cce0330034fc19fe5b2e0ac614190b56a347d0d2286924330833380cd00674069f819cc0d00162b0b6581ecd0a1a1e8e0b5a859302d521bc50de486f3437a21ac00d6406b4035a81bd80dfc0708037e81c182b888702085a018d52f3a060d4b54a17640c060b77430f064482d6a1534858c16a921ec11b610dc111a0d6035be0d60040142a68357c1b9e06e8020721530083215821abe86b006ff841fc94641ff80f5487b147e7a31780c44599a0ffc0fff0bbf839f90ac81ce60ffc056902b287e283ff03ffc0e6085690f2507fe07ff83f7d0ad239da0cc086664330833380d3206982bf708df4288219810cc886610332819c40cec047542408227c234413e009f21d8e0ac65c321ffe04f90e5d0fff027c073082082469033941bc52e821bd20b5886604667a19840cd0067d035184c502c6216ca080085ac4330034fc238c101a08a404350247119182d6a307d183c85c22d2b04694b210cff835801ad40dec07080381117388cd070a83028561858f85b802d545b800b1616aa084a1602433ea33fd0cc20cce0330019d00ce658ae0d6006ce0258a12c1092a40c20e10870a435801ad00d9c06b321eb06b00db9058c1dbd05ad42e181708327417acb41418882bc416b50bac181a1b3e43d60e10870a435801ad00d9c070406f7818d12dda18d60c6a958a030f0b7782002237d0a2084250279850642d5a8d1f434821a450d2486610331833380cd00674067b01a540ce606800b6a0475832486358228046b837b237bd0d6006b4036e01c280a44864a0c8905ad4258a12c10bba05c916ef066243332198c199c069c034c1608823724194361c1bc50de686f4435801ad00d6a06f6038401c180e0445560a2084f02c4b04810235211ad113c089f047b811e8080c84132d8704004288216b127b01314026905ac420341174203414410b5884ac4255a134c0924852c05bf855686bba1af51afc86b0035a035b80dec0708038301c0c8aac12b5092216ca0a5a04230a8d119c2c910534029a969683328d2f82d6a19500bb2303a0800840202470592122bc12b608008d3f4351a19840cd00d1f066781019233805350b4587638b3205b282a6819302fec419883fc198020341ff81ffc59b62c9616b625ae119b2c91163a0a2112d70a8b059502cb05a983ff015a4159e1f6e0cf80686049f898e8b3aa1ac00dec59ee0ffc0ffe03fb042ec7f7416b50ffc05ed03fd164b83210190c23cc1ff81ffc0dff0b35a1fe90fec8cbf02b4907f82f68fee832c864483ff017b40f8407f02ca10c3e0c89058b0c670c3f0c890d3f4351a19840cd00d1f0667964882c2216150b1015b20a2085350210015151a3e86914330833380ce806730949107a82d6a11e50d9086b406f782f385bbc19110b48196608008406496b94048339a3338348c19848c5c3338339c4194367410050b5a8d5f037b01039094a2dde12ec84ba426884b382d621ff80b6485e2469fa19846a74144109a6091e095b04004212108f88b205ac846fa1441084a1625023aa1168948c10010a2084810235211ad08b8089e080d051049c7a1204113e11ae0b5a8dff0382018d10c6a865402e3060e82d6a357d0d6c86b006b701c100df0572620c886b00382018ac31a415a82be41958ae341ac00dec42d21ffc14a10f5115860a2105104269812b50958891e024711c582b58adf8291250acae2410e4117c576225b810060a2084d20497814200958867d4330819d00d020685080aa12c8087613162832101a20c886b00378816a90caa571a2b88862a16ef05630a730400428821348125e04ac48d48540433ec10010cc0066c0203214d4859c101908b8105a0cca19920b5a90b40307218c50c00062016ef15c72b750b7743150634831584178ae241ac0382437bc0e0c10b40c6906c30a0284744237442d00c6886540c1d04c42a450ffe0acd01db52b5a8bcf083281c102aca863546f7a18780d68070a0c8915930322214180bf815870832835fc0d8606cb0369837fc0e0804960308218d509868c3e0221822bc46f43ff8161e0fce4ac20564c2b121912092c13060b5a8708438521ac00d68070406f7842d016ee862d0c690c3e0abe2417c85a41348125e12b2179e0620031aa1c110d6007080322218780c6a90650e09063148a907048288216b10a0004d3024684e852a1691c04340210d40aa406680a8001a480b6485342089091f02968410835a070a885a013e40c6a861e09ed864487ff02c3c1f9c90b40310018d50c6284f6031203d7d2a868661033e811e50d9086ca435a035b80d66070b0a9f819110c8a54c20a68049b02a1a12ad0a54048c0b9705ac469f81a94243816ca0800840142d621230123e05cb4295010392a00041102d9210190a680660483505438288216b1095a84ab428a047150936045102d9234fd0cc20688035401870271416b51ffc0bee0a8581e6917ee05fc0a852147808f28d8e436421b290d6006b406b701c101bde070b085a018d116ee862a0c8912120a210bf702fe0417c0b5a8b7742e6018082958116929ef11c1080d0400469fa1a8d0cc20668068f8333c20888535080d0ffe0a7801db520c886b006bb85014222c2c382168062d0a718191129aa8a1e028e012f00c68899e438221ac036ac10050e108709438521ac00d6406b4038201b580d660634428d0267d094c103a080085ac47ff01911193c0a1e0a5f811e51b1c8d8f435801ac80db806d602912267d09ec092e07afa52e10956845c25ed067d433f219840cc60d3f035601a90a15414410b5884ab4256212400a2405b243502198c0d1606ab031404ea825e845a408f28d8f436521ac81adc06d6038582679143c19121ffc13d603b6a1208280e856202b3015a01f7e87d94a0704e840f34941909d4a347d0d2086610331834fc0d4a06ac0352051000f40945442210417c09f210644358037fc0cbc14470a3ea5120a33416b10c6c8ffe036e037fc0a449448028683d7d08f286ca46b7042d00e16060e4322217f82674064502d9231d90a68062623b504004200a14640a0c0977032221c250e1486b2035a01b580d6604cd4207224b8082204ab448f84068a238197820be143c4283041941bfe04794365235b80e1606444302141a823ca1b210d9486b406b7037bc0e1650aa0a2084d20256a247c89dc5014287290650da7051047ff0130d0984848c0256a13480f40906506bb837fc088a84ca082f941a835a06de82d6216b50c6c8bee05fb817f016ee864442e6032780b648c764248014b00c32170625b8101a2168183a0b5886604667a19840cd00d1f0351815190a8a852c029a05b2833ea1a010cc20668033001a489d4c267c25ac4f8d2806920220ed052d0a8d054d083221ac00d700d77036981b681bfe088f4447241750d6806b306f784f7008f286c9436521ad41adc06d2038584789087c086e425a842d00b5a91460308247e80bf8465620c886b006ff841750d680def09842404508f2870b46b706ca828821348899410010a2085ac47ff04e790a02089f0240811ad0ce286724339a19840cc60cce0330034fc0cd40689067f81a442742079a49d484e5d27600406420884e88267405b242e604c500f40860509c003efd25ba1f660b58891f09b2810d009c485b242e00410820023ff80ac4056602b403efd240e1f66226210060a2084d3024684ad87ff04ba02622135503cd24e3c2726105f032f042d020cc307e0b58938b02d92417c99d4237d0a2086a1499f934e87ff01730262807a0430283efd26e6841109c084cec3ecc417c080285ad45bba411c17ee040e46afa1acd0d6006b406ff81c28202218421ffc133103eca11e51b1c86c8436521ac00d680d6e06ff837bc0e16104726790510448f81144095a84ab4517014500936046b4338a19c90cc20663068701a2409b626fa0a20867d467fa4ba90cc20cce022892b78200214411a7e86a14351a19840cca06680338819d8199e101542032120008a211ae25fc866502401160880892d482b193028288216b51ffc05bc024802ddd095a8602026907a08200214411ffc131d4330819800ce80406480aa1144257e848002b1811ad1f7e86734302833380f408cff26290ffe033e8347c262807a0430283efd0ac605340a8b0510426901264256410011ffc056202b3015a01f7e87d9498104afc983c42d060fc4bd1080c85340330241a82a2c144123388d1f49708691869fa1a850cc206650338819d808d48459202b091f0248108a8200216b1257e040643302333d0cc20668068f81a8c90241001253c14420a2084d3024684b6d095a867d467fa1984199c06740339929382b1919c8208840e82882140009a6048d2567040042100108c203446c00c081912213216b6080285ed027c04a30183e8610489702239081c841b025821b391b3e86b0035a81bd80e100e0e216f05104228814b40a8c8d1f4348a1984199c0674033984055090011ae080085104256a19f50cfc8cff43308198c199c0660033a034380d12067302032405508a2048004df2233d08b4136e0cfa8cff4330833380cc006740339929488d204108200a213c20741019202a84590240046a83392198c344c1005109c103a1abe86b3435b21ac00d680d6e038201c280df045560b2a0f5e42d5a13d4080286f14379a48a437a4480820ec115008f30644432685228200a498d0896044c023b023b80eb804f90236a1b0d0d8886c6435801ad01adc06f6038401c041c1e4556249c907646afa1acd0d6c86b0035a035b80db806f106ff81c100e1406f802d5241fc0b2c04f908aaa13f009fa148a247484fc027e81f0009f20522436e21b791b7e86b0035a035b80dec06c4038301bd42168046e431a22bfc2d54100509f21150023ca16540b5686f14379a1bd10d6006b4035a8357c0d8806be2445042922fd10740b5506b0035a01ad41abe06c4035f041d8221011ba0b5a854d084d853082d2064485df0610829a11da8288216b5183e8610430102fb816ee91fa07972140009a6048d0256a19f50cfc8661033181a040d0804b312df054648ce014b4203415190a5816ca20bc1ace0dc806f106ff82a3d0b5685752141046023c505ad45fb818410b8a1306080091ee0203210840a6a04ac420b2473c33ec16b10cc08ccf4330819a00cfa06a30255212402d941bc50d600d5f020704018200a3639222686b006bb81b90213e223a093617560d9086ca435a035b81bde070b0823841a43084100508c0424e0cc219b2080088df421801c811c7c852b02b1841bc2ae429b82d9410010b58849a024d908a83308660833ea19f90cc20663034081a10843446e0203410d02084237d123e11a94212010d00956847548af867d82d6a307d0c208602216b11a9080d0549453b040e848f814b4084804ab48c784108331866a82d6a44f4230014f2091a12ca080c852d021205468210814d42a2c1ad06f7c307d0c2085fc05fb819110c002dde125e0508131d04104256a4558335410050b5491520de3067408eb06f24379a1bd10d6406b4035a81b840dcc0702084f054a82ed0c1f83580d5f87ff813f009fa07c6039b21e3113de0522436e2444036f41274275442ec8ae436390d9086b0035a01b380d660def085d90f584f7912c8200a10f8849c16301ffc058d0fb310c542d92347d0cc234fe0cec11d60cc219d20d0086680d2505ad43082307d0c020603216d06894331867e885a01841216e307e0d600d5f081d040146c721ac01aee06c30447211b90834444e0ac605330a8305ad43082450860fc19342cf419300c888a0e430002fdc5bbc16b5175e14f208008d1f4349219840cd0066003400101908420498095906f84207235b835b435dd220c444a223a1122483221ac01afe06c30873011b108dc8590115f07fe07ff01fd81fdc910c08f304794200a36390d600d7704472106888a435b80d9411e608f2909208030d77435ea1ac00d6806f606cf10f98364243bd0d680def2177088e420d040e8842101182cd04758200a1534096084b14308217f5097c040e42912128c0944287e217604b0481f04b1885906f38200a12c10946103a113c11ae0840045d08d50d8e436421ac00d680d77036701acc208212c20cca1a860802854d035c035dc0d9c088e4447a11e510dc86c8424981ad0095c86b3207f07fe086a226bc09b21e4a0ffc0fff073f21360398410050e028703435a035b80d880d7e0236222390896043220cd040042d6215050a8485e002120108484541648151e90650dc905ad42f2817a45bbc17185bbc42b42d6c191117ec2dde214416b60934105a0d681b120c9005c60bfb06b506cf84b0885382ddd0bb20600031921920322416b50b8c0bf603192195032242f3c0bc62dde0dc0427a083815260b5a854d0298a2e380b8818420a94854945c7017685bbc16a920ca1bc608f2840e436421ad0359c108420341ac8375c3079183e85c20bfb040642d92333d0cd01a8e096625ba20b441f20d601c220938101a11be8f7e03f6847582d6a17d40bec307a0a9a0dde0b3d08df43ff01f041fbe11d608028426081d05ab43082307d0c960cae0c890553434b2198434a41960291424784b7c198468fc192c322440806074333c203437fd0d600d8e08f308df47ff81cd41cec11d61bde86b4036404798296014d082b41ac00e1019120aba854e0abd08df42d62414008ea87ec03f885b282d621ef80f8616ca0b1805a30b5508df43e201fc823ac410c447416b50bd005e416ef05630a870401443f040e8200a22390836103a08028d5f037b01039080285ad420d81294111c8b7746bf22e3c1adc07030c21040142d6a128c0948040e45bba1ad91adc1be2080286dc46df21ac00d6a0d5f035f02239087c103a080088df43ff01f040fa80fdf0203211d50cc886650ced08df47ff01ef00fd411d60ffc0ffe080381fd81fdc87f803de81fac0cb4065c0c8907fe032d81974197e07fd03e101fc00ff41912

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 11484 15579 == neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 11484 15579 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 50] (by decide)), ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 51] (by decide)), ⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.sepC 44 (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 35] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 56] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 57] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩, ⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 50 0 1 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 41 1 2 (by decide)), (m.bitC 42 1 0 (by decide))⟩, ⟨(m.bitC 42 1 1 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 1 2 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩, ⟨(m.bitC 50 1 0 (by decide)), ⟨(m.bitC 50 1 1 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 61 1 2 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩, ⟨(m.pairC 4 1 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩, ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩, ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩, ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩, ⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 1 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩, ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩, ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 155, 156, 158, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b60 b66 b77 b78 b79 b96 b107 b124 b125
