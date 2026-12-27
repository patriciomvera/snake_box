import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 37934560485379) (.fork (leaf 90718904295555) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 8247209713667)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 1351717) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447385737) (leaf 128104984289417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 99517816152213)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035271) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (leaf 130306155323533) (.fork (leaf 121509793800333) (leaf 130305886822541)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135158341) (leaf 64327135043605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007331) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127393965)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129722695761))) (.fork (leaf 62129722499121) (.fork (leaf 111225898279995991730552880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 66528440295481)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833459) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4292897)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4260199))))) (.fork (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 548875) (leaf 1597451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 9663832080) (leaf 9866182672)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xf840f2704fd81fb81fb40e8a079303b780e880670032501f44a08a07d207ed83eed1dbe588907ff959c4acee56860f09090f029603f5c1fb40f260a0fa13700e880fde2b1fa2dacaec88d6a433c03458245e586b2c30a2af80ab80abb04bf02ec80bb00baf0755955e51d5c55786646573985b595905aec8cccb06b3a1ad937de0ceb033d15af102fd60100fa4552645b595905aec88c0a0607953701ace8d6a46b5a1ad919d606780679019e81a16069c0350835f81a2c06c4069b833cc245e1f732c1f160fd140c307c6abca16f8ae7c1d6ab03160ea14b61d1847b5a2dfebc456071b00a0f6b47ad360399d8a042a238981e857b5884d605478365c09c887300375240340d900abf46f301bd80a700a0a1d662812563ee8c7a04798326d142c246a1d4ed5796812210aabe0c2978b01e557945bf816f8af828eb343ad210aaa06d60147ddc1001755c848e68ff03ef937de88db046f05bed7e4421febe0c249d0ca48ca64535814d814dc07be07bfb55cd1d568b7f02df02dac10fe0a0602cd01f111f16d6416bb22302818160d67435a235a91ad68ceb0677019e019e4069c06bf01a480d3c06a0068b01b101a6e122f2be18281c1eac8a5e2be881ed1a546064129dd32f6ca494471a195f4bc45ec98365c1b5604664fcb21ba91bac86c8036501bd82d5684d81ea78a47ab9d35e44fb9d5e780fa256416bb22359d1ad48d6b435b233ac0cf00cf2033d033fc1a16069c068b034dc19e6122f2bcfa2dfc0b7c54dc0fb995e881d6687546b9d03a9dac920c4b9e5f50ff26659337e96043ffeb6641170aee657872b20b5d9118140d6746b5a33ac19e4069c069b95e3ca0fc194999e54ade16fe05be02cd153703ee6568c03d4b5ce87b7c10011ffe0561056303eb90808080e1032a3d5d11be0c6602d1235691ab68ceb067701a2419ee06860917b17287ff954fcab56575e4917a1a291a2c8cee033c035781ad4576447d7216f8ae7f5d8e40b1590608008562056301f518f7c3daa08008fff2baa21588158c0fae42df01668ae7e557bad3d56414605081610d688d6a4677019e00d3006c42ba00507d0b7c52bc02cd153700f3c96fe43640363cad21569e283ed649ab4d47200557a29dc2831598e11be68f2194c8fff04b595c9d196e0e9b03bc01f301f6c0ffb4787355b512fc0b7f05b581d790fe8d544ac830fff2b8aa3a3c1dce07c607d583fc91e0ed52744bf02dfc0b7c0670029603ad90fe08fea6665cca787ff955b516d65705453301cf81d9e0f7b07c7a3bed12fc0b7f0296159051d56cccb0f890400449323ffcadea881604670233c09320eea581c03af9ac86097e03b223a790a5533fa124c865247ff95b8514ce0534073d81ef01f1c8efa6b21825f816fe05be03d523aa91f0e8f8a4295133e4c4243ffcad72074907d701e110ce056cb07b9a14a0ad9e07b06b20b5b10a56e8eb745430f69da8b23d2e1ffe553f1ed395b1075bc3ffc97888d9706df0f69c1d6e852c2b20b332c40b0c54d46b3a1ad919d6067a067f8342c19e7337e0800d643085ca25f8a8b60b7f02df036ed1b7c86c806cb81ba80e404bc41efb013911334569b681415a8d08120670ad350670020035a4d0ac40ac603d021f51acb23daa0e7159dea05056934745a1d191cee873c695c8e7aab20b53705f881d5208028bbb666d2365e93cc249d9788cec506cb836ac1b7d4a12acfc8ca647ff832d81d36077803e6159dc7fdc3f6cacf28e8f077381f1ab23d55b5170c507e0f028b8603e91599caada8fabacb537df2b201596cacd056692b2221f48978b549e08801dfa08803c2e124e893b073922e1aab6c24990ca48aaf453b029dc126c8caf42e84f5982200f0e87fbd6478543023ec8f7c86ae46af2357d19d60cee033d0342c0d42069a069f02469155eb0b1a50d055e2ad5900d87ff81dd0aaea3fca1fff492e1576553f2173052cac7d04401d7f07d2aa4f06702822848dc315e141f68e322eed194cd5fe45eb8315c0c580c5a062d81970ac42d0ff08ee825c8997e4c8203f4b03d882783ac643fa23ddd759ac56d6597075e443f825f80b340a062ab6a16f816fe07f843fa333a099322cfe1deab32791afc86c04675819e00d320d6706c303558a4ae0f77452d957fc0f50bacd46f7237bd0d940d970364d56f87ffd5f883e9154990b7c0b7f2afb93208759451988814249d194c845c0503021fc12fc059a2ae4214d814dc0a6f024e019681f1687c466741326477aacc9e46bf233ac0d320d6706c31495c0f688a5b25e22365c1b5606f207270232d08a855cd079fb574421c47ed60bbc16e44b76a13a493f4135813e688b222a005c00b87419c00a5812370c5781fa99932122f264f210a8140c55b9455d04035ab56203c1eb755a2452f154fc1facbbd546bf21b0119d60678034c83558a4ae55ab2ad4b5c18398354f4398d5690ab4c061a0f6d4bc448a2d58187ff82c5c5975568040783d7a124c89275deaa35f919d60d1b034c9495cab04203c03d4b2f111b2e0dab06df01bf81c5c0e3a0465a1199a4e2845402530252c127c5578455fa24d9173e05428f2f387b3a314bc446cb836ac0dfc0e2e038d4ea1a3ea0f7da95e54114757c36f81c7410b9176f0f0745c3552787ff83e3d1f2c0f9baa9b0dab06df1a9e87ef155080f8407ee07ed019c0aa9409fb074501d10283e8edf287515534a8d80f2603e881001124cd4db44670233c0edcb30b292422938a4d0552d6a57214c012e4450299fd0ecf03c603deea93c13f00e880ede079301f441dbf550e0a59332e1d1554c61dbe09fb03e1553886df236fd1b2e0d9a039006c017becbd8e0fdc0f262a9801d100fa20fda076f1549ca0fc3ffc0e948b2f9909075103ab01cd81d3c0ebb03ae03f5c1f0c06702a6da16501f76859a05979540d149c0a570325014b014ac05292a8aac9610c350c16aa24077c65f6cfd3825f14911201a8e5e439821cc90d900d97036701b681b2c06e017f78cad84ace1ea6aa0084be2a798781aa78953cc0f0285300220149218f64a05846b5219e01a2c32584ad8472d84879525ea30c2ae80abc100d472f2397d0e608732436401b281b2e06ce036d01ba80dd00d96039001b80a9bc890fa9b13df6194f448f860553afaa6ba243c1f76d497a8c554d342ae012f8a8ca3bfe0c34546307dd23bfd658a357646cb8375c0e401ae6032513f550a6054b446050816199d20d6a43d0a19e01a2c15b02a5b152e10abc100d5ed4d1c5a8e5a5fc6396c29580a5308621d5ed24f421f02818997c16b86f3f54aa63d934925181549920ca48a4e02980f85514bc47b243c1314081deea05846330359d1ad48ceb033c035f80d880c9b430c1acc83f7151d8a8fe549207c350f2852702adc0ab80f860338149a00eb8541542150ca7909c00d8f46cb21b201b2e0dfa071b81cc064b14f92124e8ca645c502e2c1d6c897e02cd14ee1a890176a12e4546f430d01f99165e4cd2665b53bf833803e18258b51ae0ab95196a1fe51ba42ca151990ab9518ea8c68abb201f53bb9ac207e4829601f480fdc065247c31503c0c2351520ab810b946df2365c1b2c07201efb3dab8493a3299a8768b8a05c59153ca88806702a2303ad98a92d3b8471ba9295efb543fc99f41f9a12d6097e1b0b23ad90b280b2f04ff01f998ee93cce13f606702a13a1570157610b946dda36f90d900d970375036580e40542c21cbb26f9937af7d8165e3dac287f87a2aa0fb04488f648c0a287f94ebc0f6c8a5ba1e7307c2a0a91efca4908ea64337040358f64873046053dad852d819c08faed268060514ebc3aa410a810ff502e755c88db2fd75402455d8c1f18a9e540544ff87a68338143fc6b090786653c8d8f46cb2366d0d900d970367037e81c6e0dbe039801c847bec53e442ca02cbc13f60fda29f723f5c85cc3f5c201a5248452d819c0a7ca075843db34ebe18ad43fc75954eeca77e143a4dea8450d658a100d1f6f100e1a4920a5e052d94f3513fc0aab02ab01d700ea8875a4759abe30310697fe40b153c743ae21fd90fe48fce44b9524c83380be308274a05869d78eab91ede88df0f530927465322e28171732e2157cddaa0a3cb0a11477087f02cd0281899708e37471d21b201b2e0d8fa4c55394502c232581ace86b446b5235ad19d60cee033c033c80d42069e068b01b101a6e122f049321949a4668a76053b829c8126c8caf4503823d9834c1001124cd34d44b5815701576097e085ca36f91b2e0d9629b122a1840b08c0f299a94adc1ace86b446b5235ad0d6c8ceb0677019e019e4067a06838342c0d420d5a06bd035f80d3c0d160362034dc0d580cf30557a281c0b385295294ca14f0126c88f6024722469104c11caa6a6a05846b3a1ad11ad486b64675833b80cf0067a067f8342c19fc0d160679d313875d01d781d4c8eaf47570ca79ed5d4c39a668d33a299d881611ace86b446b521ad919d60cee033c019e819fe0d0b067f0345819e74c5212e4c1f2150c533542a9025bc621a8162a56f4a8e40b08c0f06b3a1ad11ad48d6b435b233ac19dc06780679019e819fe0d0b0350835681af40d7e067f01a781a2c06c4069b81ab019e6122f02ce14c51150c0aaf695b8281e94dcc1f15ed491dd023e023d87f22fd8e08008926502c2303c1ace86b446b5235ad0d6c8ceb0677019e019e4067a068581a300d420d5a06bd035f80d3c0d160362034dc0d580cf3091794b7108f808fb047b010310b38093642360eab9082852e30557b4adc0a7804a202d05299832922a680a880a370e30232bd197c326e0800892657b5012391234842a041301031107c52bd454d02a1c126c88db046d0281c491a8641207f903e41fb60fde2962340f075754b0137de07e45ab28fbb902f83ef96b083f2ea56e60360b34087f28175273846f829ca678c24990ca4a05846b3a1ad11ad48ceb0677019e01a1606a106bf01a781a2c06c40557a412414e60caf502f0936902c21ad11ad68cee067901a781a6e0a07a50d5295053b81949195e8634063f0c9b820022499a04cd28a420f0122411ec040c449b21050094416820800891a524222378c07423ec0c82449a1c5c071a071d01cc0119684664806949c5126e094b10614bda86eb81c80360084e4426401325047481dc40eb49b2124e849e42a40259c9cc42afe7b588d9706d5836fa81941668140c087f2668d26086cb836580802d25a1777040145dda21fc20e88d9706cb0375c0e0c07207c150400447d9018511bc08df02062281c107cf8061db60eaf450352488595d24782200784847b284d9bb530158325524485b78ea147d3933cea3bc842a28fc81f0808008670291ba205c0f1c5045078fb00fd165f1b2a0fdc0fda291881f468e34194999e42abe15f609fb0200a2eeda43885600563815901cfe0ed62911b32a9a1fe04401dfd07d04597932cd80788c0a06cb81c182c3547f00e880400449334839102c08ce046783a799952c03f42960c1a999fb1492a41840f9807f0eb2459581f448628a05846b3a35a90d6c8ceb033c019e819fe0d160679bff385b90e57c48f4166864dc93b08079040145dda207c12fe0987026201ce80ec20f1a078f01e640f385045033801e4110fe044003a921de9a1fe07926066932a180788c0a06cb8375c271547651e3c504521902186a066c3c98a34e51a928e5947190f780faf03ed01d590f9c867003051406c8d0e1dfa08b809fe0338146c9a36a50451f770c0a102c227291ace8d6a57b1833ac0cf00f5a435081b12389cd9456a44351e1ac1b330102c41f6861664ece0f9d51ae585981df964f41f3aa08a07e107e303bfda19b3f560ac050451f3d0afb28a7945e8a344861a8ed1519828ce146750e70b2790e6d0670a3350756593c877ea87a945ee87a4117013fc067003e103f680800d184420483a686288a0584605030581aceb2f7067583a1919ec0cff0595cb3f83e881fb809b8472f42ca145f5139f35026f420ef66825b182833801d10a2e44b524200a2eed158e0564a20309fe04b9145a50ac00ed607bd03ec81f6e50ff8ed1515203e891ec9181432f707ed01fb840b08d6746b521ad919d60678033d033fc1a2c0cf3076f143fc23ba07a26397a1651ac1c1ef00f900f97a28309df289da39ec0f780f7a03e403e5c0ce0514465a8227fa8a0c3be963048c0aa1b1052c04b911ec9810ca05848d406a1820022499a21c881604670233c08d00498076b03bac1dde080b2873019c01d7cd0f5029611ec98f7e0c0a0605881611d3cbdac46b3a1ad113fc097206cb833ac19dc4cfe435081a480d3c06a005bb02dc8192c04d403b821dc9491a0ecb4547c4b98200a2eeda1f685600563815901cfe0fb207db91da10ce050fc687f83ab961ee5b8613fc0b2b04b94781a8728efe87ed143980fdc0744287990448b8ec305a3ebd1efc3a8543c48f7e3aca13fc09722875a165016564cd20fc907d1a1d30b1799a5411203f231dd23c0c243ca0e40fde079381f48a198318246051433508008817282283c7d65ef1b2a65ee04dc1ed62365c1b7c06fe0717038e8a19c06709705475c8f8b04dca0970927684f03c98a15050bb285c216a053da4b1b1b5d2bd7909020558024f298d11b7685b14a99059421390e1d179251bc56124307713f20c650a0888d97195b015280ddc06f206f9838e81c9c3abc68119ac68493a24dc587c8c0a236d9427ca0be46f146cbd049823a50608493ac999611c507e284c224dd6174249da0f8b0286844012490922d086447f812791b7c86e046cb81b380e40406943993123836d333aa362c100511d6041046c7ac95c0d9006da16678491942d8bf3e36dd14c11b2e0d9606db81c808a4484924248abf3c8f76949a1e4c0fde2834215801e3c3db9193c83e7d0f9c8b2a651d0f2728311418c64f250457b9750458ed10b1703e9504da36284928493a29ec0a8004a4024921b691b6c8db746dd21b200d940d970367039780e500e3a03970b00d5b1413708608867004e7cb82838d133b9152c2c5260b70afba03f04014493a1279a0768dbe4207020781b2f1bc661ee80ee124e849e46dda1b790d9006ca036d036c8121cd83e124e84664d5a2252e79c42acc201a867225da81cc136b2f6b60a50052a0f53052827ebbaae829532008493a32990a8006648ba7064a0338018281e4d406616ee09fb976d065247ff93fad189e06280314819581d34074e077783bc80f380f9a07db83fd81ffc0ffa67fe81e19097c4fff075daf6f116d62e5f67f528d084ff0165a777414b016ee134e1471aeca81afc86c04361311fd19d60678033d025f819d40681034403aed0b2d1f1e258b3fa29e7646788fb54fe407ff81fb11faf3f56121e052c05bb93f601d6489fe02cb025c810ce0744181a8815a3d2c11723d5c123911bc60561f76cc839f9f0529052b084d19e683bde1f0c09fb03c0a3a281dbe4f4307ef01d109f888ed607bd4f86a7caa3b381e3407c927dc2165816540eaa43e02f67d16d64f87519d4f90075533ecc88fec6d8519d0b6b02e082df81f0e8f8a4d09067f431d21a034627263ac149c0a56061d03d9d0f54cf9627cfa27fc62623cfa97368d97037701bc862620f3e4547813589d7a46fe0abd3d7a9f0c876103bb13e349dee845c1ecfa2dae7b14165871148e9e65cea2dac9e98cf3b8d1107d227ae93d7d16d60b7327b4a11708c56174727bb91b6031ac8fe6029811f86379c100517768c4604c3813100f3405e802f501e490f1085301abb227fc1b2ec84208028bbb429813d859ec484c403cd1139a36c4f4c8759a1d4a36bd2e9a5e94c8ce5cdc16589ea28b6b279e1193832921ad11ad48cee033c036380d881271195f0f2707ed911fd9e9245328a794b2647f322dce30ec3f6c88fecf45021f18d88dea8c4d0759416500e880fde07ed81f081e4e07d29dc3045c7b3f100d62992c5003984249d416e9afc1061049e87ebcf2f82cd02cbc1d6cc7810fcd4eb9033801d109e0a896b0559042e512fc04be036f236fd0d940d9a0378837781f76860a2788a1d801e6c07514779a14b016ee08670d9021358139e04e623c8bd9ba785a17901dde0ebb43c3214b275253c259d9c1dfa258a453903c0a14b1159c10019dbc12c5277ba205c1e6c0f1f430513bed16ef2f761de6cbb645b591b5d46943eed0ca4860a2773217900c500629077783aed9db0064c46bf21b01345c8ceb033c010c236341f449dc4852c05bba2b383c0b2f4916d646d79651045c07ed03c989d9a860a03f74ed485b582ddc51a0c6d80f0d4ecb676701df9087c318245b5cbb685bbb27687e301f381f76860a23d58f67d16d64b1f964d0dfa437f21b201b2e0d8f071f0375c36b312fa14f421bf455fb03dcd7342bec97888d970368836ac1b7c0dc606e501bb81bbe06f2037f038b80e340e3a039801cd021720670096281fba74a4a38d1afc934889d90927674d02afd97b48548024f22e6e6c0c249d194c8a7b029f012792289398a124c89274653337250a700558053d029ec0a7c04e6024f232e9095005d40665938b19c904e6203a881d581d3c07361a8f024d99cf44d3f0ea1052c09178c9600800c78c45dba2dac16fe05be05c703acd0eb488db1ae0a81611ace86b64675819e81a16068c06798246938c05dfe0b3447bf443f8232d08b0046645dba2dfc0b7c2c49666d33351163c06c946cda1b200d9406ce0375038281c0e07211efb02c3d09c889b215f50f26272281d12718c1001124c881604670233c6a444d404296025c899fc8b6b05bb02dc88f18877043b922cbc963c876e422a2699a717934fc3c0c14b012e407d199ff040067112130009840e7303b003c3d7b3688b30d318751a6fd938019c304e1a270e014b270a41d599c2c1e820e6cce161cef0e9e4763a166810fe5b769c20a05846b5280c63d8d380c1d4c84d604f9b1bf88e0a0c3a091783139155e8d734547233ac69fc166810fe1ab41e8d4d3f03a823bd90b34087f2ddd4de0269f83af80efc07380493337b097340ef65ecdb1bf866fc0454049b256c1849c249997042058477b2359d7b36c6fe067581150126c95b0067fb09384b901001124c852c23eb11ec40fa2205803a213735119c08cf0763b01857b36b37e05b59142908a8c66e40b011dd264110c563c64249d157ecbda42a102a3c0a900cbb04e701279127c0b9b26c0936b19afa0e77076383c3c0f404dad4296025c88f0207a2459791e2116fe4c7666658f47a6d28ef6875321d581d3c073603a8936880ea0cb9a46051343e5c1414b09b2818f51b2183acd16fe047805dd31f5d129e8b2f043d82c2c9a1e229a0ca48c0f102c250600d688d6a5886a33b80cf03258034901a601b1c06c405dba32bd173e04e92260066a82cd11efd176e85be58a5040066ada30287bec87440390a1b381b364d714260813080ec06b829ada897203e883b7a680410010802892665cd03af80efc351e1a91056c0126c90b3422b022f91116041204a7ace1111dc68129a1e4d5803e8cd45820022499098204c2073981d80100e0406183d26a3c19d615b0049b233d819fe10b34435a14b08e3e6d769a2e4d3e43a20d4782b608ebe65c14b9aa68e0d4786a444d36475f332a4170c4b8264ef04004200a2499177689365ac1a1158085408be444581048129eb3844473823b81074041042250363d1b368780436401b382caa06ea0390c7d8820022499088408861a9108be82002249912e40ede268021108110c35224937092746532131809dc89de44a381988145686f446f521b200d940d8f06eb0ca78fcb414b08e68d94699f9042a2784816240b093c212350b2f99a506a14351233ac0cf00cea0687047763e5c15109c5423ec150c11e912350dbe037f01cc08e2cf6a2494abf3e13fef686245e8b720344a33ac1afc0c9e4327218f818fe6f3e16e411dd17b52eab97db85fae1b560dbe0200a249d1196b64e573308cb5d7aab9987c34cd0860547b2a66722aedb0fd3330685cd8420abcd87e16ec205846b3a1ad919d6067a0685833cc23ba091e446f3f6397b006b683384c8886c7a922c0922849262a8a157a2ad41769157c2ece1c6e86c806c7b29e83e8932ad12fe076203c601e38991e4c896c2107d29951087f1d5d04401d7d0f869943040045b9048dc315e2f6a48eecbb88793932401dbf3246080089265d5c824797436123a0d128d164675819e01afc0d6a064f218c5f7041d1264543b7c658c8abe1bb52365c1b2cca7a8fae8abb6c270b76208b02dd8315f109a0c343a1e097c1e0616d60b86091b862bc98f44c260787039ca63b425c82b60a0674d7c4bd485b582dfc0b7c0b86091b862bc98da8e6f26130ebf820022499988a844204430221c0e74073e073f81ce11d16874666138ef5597d48d7e43602157021728ceb033c036ed1b7c8d2f034081b201b2e08bb4375036580e40042a25e20f7d87b420e7a4272239dd13340a86206f4c26077d83bf80ef4206765ea2ef551afc8ceb06c31309c97a4855c085ca36ed1b7c8dbf43640365c1b3406ea06cb01c809788329e1efb01df11394af631c390ef7855dcc2182002bda923ba442625dc205583a21307112e40f2625e14be7849323c9897a2447f62a732f5d77aa9af806bf21b012b600ceb033c130140d8c06a20be432f350c7c0c3e054582abd97dc19aa0ca4c47f45c31153997aebbd54d7c035f90d808ceb033c036180d4416e44653830bc124c9fda04ff83bd91516386d4557a17409da440350e608d9797894bdc03a212f74080092370c57911fd5ed491dd221312f4437de4bb81f7d4bb61e3f074497b108fb60d30ca652a94bc487934bc2a5ea22e1816fc3efa1dfe85be1e0d0edf97a1059683a14bb6079312f1a23fc19491dfe8b7e0ad9a3ef977aaa2ca1afd0fbb45c3078186cb0ca7a25ec100188fe92370c578bda916fe05be08ee910981fbe88fa1fc6840c87934bad86532363d1b2c86c806cb837e80e60100d356307d103a212e710b2c46fe213803b7a5d043a5c0eec461d42cb11bf884e015b0087811eaa3cb4f6f074f4f6f07594cc425cc41100170cc60a17768d9606db8375c1bde07200ae7b2e29897c8482026c017f8239493ca123f0bbb46cb0375c0e4015cf625f22f6909b041321814060a25bf22e187ddd2d9d08801ae6476d01d040f9c0fc603f083df81b2ca05846cb8359d1ad486b6601e233ac0cf0067a02ca033fc1a2c0cf3965b4b6342ca01fb80fa32d5a0802c03c62408365c1b6e06e906eb81c807b58360f424921391897d1bd296644b4e25a883abd64b11cbe8f7e3eee1efcc7bf1d55045c04ff03f6840b08d6746b5233ac0cf00cf6067f83458967e4b3e47bf2cbdd38a52cc420052cd41db407a14ad8018688e688529052b103e610c4cbdc0c34076e892d4b2e1f7708060405021ac8914186a3ab410a8087c0eaf44ff056c252c418285b0711fe0c14447f45bb82dcc1d668782421f47daa36c078185d3824288c5e2eda1dbc48c846cb81b441b4e0dab06df037280ddc06f206f981bf00dfc0e1a071701c681c740e4a072701cc00e680e6b24e0a395d0e588e5b439721b200d940d9a03670363c0db00dcf070301c381c4c0e3e039101b980e2206ec06dd1295d18140edf0493a329995cc8a660535814d80e7d293e8fcc07c2253681d10953607ce07e301f8495b60eaf44ff4ab982cc86d648f0820ca625f0bd8c8f044acc05db32b358c6c8b9605cb815052d142cea56542e9c174d2556194c8bae2562832e9190f27360802892746532196017360664182da2afd0962096618fca1062524c311808b80b37458b91e0c0f42c784651081005124e8ca6459d129e8197485cc05db22e9c093c9acb055fa2a3c8f7a4a9e44d789ec809c4882e08210bbb45ed2cbc5ea841fb8951289fe07ed01e0510ce097203e885d991ace8d6a435b233ac0cf0067a067f8345819e720d613f612c503e881e052ecc8d6746b5233ac0cf006a1068b01b10245e1703253c0eb2a4ada18818b546d648f0820ca625f0bd8c1e8c8f5b47b7229c8150c052a155f04004493213f0140c09ff1319b297508120886074b03a680e70873648cfa5d99235033fe0fdc07d1075924b142e8c3d1a64bd03e6124e8ca643a21292d14cc0a6b029b01da41ef60f9a07bfaf34e47cc3b7c13f729021776a0ca52a3a231d114e898f05ed21910180e16d20ca4ca1e42f2018a018ac0fc6623fb1f98214e078642dd03f9d94449b590503102ec4194a547625f03d3d13142f6304cd03dd9150c07b24294029c80a18a7983045463242e502ed91856cb8a0fa2447f6509210a88fcc10a7205d81f081f76ca1308fa878188850f46896281005124e8bbb46532311893dc456863f30429c92cac63258cb8172893a00bb645d382e9865c4849e465d230d816340bda58f922d2d0c8808ef023c02d6c082084cc04d9813890c0889ff0c453cd407ddb2571124ec9e4193a22e9c093c8a060dacb0de8200a32990cb00c8705d302ed98c6c8b97054b8ec0d19b6881a05dda281836b225474853912f88f080601136f0ca642e5031acd63c249d1776acd7459d024dc2e4c8b6764ada2bd80c00090b42a48cdb876f83eed0fa2074424c2a29980f900f9723d78c5cd8fcc0e3e471fa3be90d9006ca038001c401c0e0e2724cb83e1d0b74447f460505d990ca0865146b3a1ad9190e0c8b0675819e81ecec8e1067f8342c19e605280755247d63e3c1005194cc987065d2c9d118d60b9619732cb89193e860e02d702d2d169c8b1a041b05728643894ea49ac3299922e8c0a0853a18380c180e3e471fa1c850d9006ca036701c000e200e0707138366c92a04964247c91f9892cac935065d2cc0c64e8c63245cb0327d0b5c32e2458d0b4ba4710781822e01664140c1b591ede2c81050b64953185a07818200a321c174c05b245b3a213c2be4249d8e5c127a124e8ca6462349438493a3299188c0f9a23f3111fd0f0c85ba07f3b24b10b320a060dac924d41974b303193a22e58193e8ba71971216b8093c861c45a5af6905292ad82190e0ba6064fa2ed98c6c8b4712b5a16c9090815f2188c0ebb44ff0219c12e4452744ff92485190e0b37603a8c9f8493a32991974c63259818c9d10b980c9f45d39020c24f41949194c86504328a1910190e0c8b03171238491fa862a062b03e681d76c7af23f30cc0c197489fe03c323f9d0c6c086704b9016e88f461eca91f247af23f3123cc3c0c1f281d56b20444ff027fc2e8e3cfe194cb303065d218d891c48fda0bb3235a90d6c8678033d0345819e6122f08fa920e913fccb6e616911fe08028ca645030c8108f5e3173465d26d641c7c86360663831a8198c06c8055fa96dc1b9606ea02a6213911394b181027c013310830231e1b2c0db706eb81c801cb409fb020022eed90688c0a188b019410ca286440645818b817b48c6f245321584158c0ed707bd81f391f4c8f6a47aba293c8fc847e603ab21df910ce097261730652644a218a818ac0656074d03bc81f340fc647f3a1ec98fc847e6075da1e1910ce097202dd47a38329321f9195c0e96077701f280fc287f243dd21ec5149e47e423f301d711e14886704b9016e811be091e5f543069468741005124ec86a4235023581cde0768076da1dc50ecc8eca5ea505d99149e0ebf435b216e811be067a186b3aae8493219491f76976646b3a35a91ad686b64675819e019e4067a067f81a701ab40d160356033cc0b38484c45330299c14d40f8747b3a1ea98fcc0a4f077d2237c50d5210d0854058102c01211823eb20320e788e8b5866c80ca420244888fc81cda907a480c4d730781891791f90906a07544753a3acd0a5005ba66a3478d233f074423ff210a8904c0f7f03e703f180fc20f7e076d91f908dba0eaf607e0effa40ea3b5c0f780f7b03ed11f908de246dd0baa877ea40b120551de40f9a223fac7c08dbb1fd61ddd1fce902087681ea4b200981f8c252901a886723f20eb2a4020429c8fc846f1032821910668607504bbe8ef6853311b7477d41005124e846a02490ebf876f81f448fe647ec47cd03f1988feb1f023f303f9d0b741e1a0f9407e1623fac7c08fcc07f242dd0f0aa3f4a3e188fd111fe8fc915a28fca07814d7346dd82dd47e28dac82819394cc7c03f546b991b2c9bd506cb81cc0201a301556af46876299447f907404e4a285447f867526c1433b438f90e40872143640365c0d9c06d406df0366cd4f4100112e42f6a5888091e84ff025ca04751f040924b1fe238831ea836d31d8036e425f9edfc23ecc64410050848242e1b768dbe437021b201b2e06ce072b81c800e64c4ba8a4b11fe1ace9b050d690d8f46cda1b200d9cc66a0c1515761ace86b64675819e819e70b160ce0060a87b5052a046f8faa1765e091e48d2233ac0d0c98714677029cc1a74286a11ee257e7d28338159c0022fd66e4118213e68454061d086d48cfccd902304249d194cb76a23c2c03c879f83d286ed4d5da17142eea214f02762e8f03e6879e2eee8efa205818c9847760654359d1ad486b64675819e00cf40cff068b033ce3b4c2a7c154c0aaa0b81a61100d888d8b433c019e819de0d1708eeb25e8200a2eed158e056403eb03ecc0fa0c31a1f3d06c806cd038f80dd91c221b1e8d9b436401b380dd407218e11092745dda32998e928c27061503f3d165e364c46cb836f80de40e3a6c850927465331cd5196407e945978d9311b2e0dbe037701bc81c740e4e027302ee90bb88b9a024f2152812cec85a81f31cbe40b08d6746b52d4786a451c9a661500fe0a98c3d613fe33b507a3281616a440d6746b5233ac0cf006a1036211c808e3e2abe2716194a124c8a76049b2115813ac22fa0ca48ca7062f8bde85474249d097404bc093d0652453904e2c557ca16c8e1086ea437621b201b340d8f036e253b85ddaa3e03f94272a0d428d464675833c81ace0d8606bbb3818344a34591a2e8ceb033c019e81ae60d6a06c5881619c0c4209e8b41fb81faf1bc213feea2e8db046e1433a11b8888fe89ff18ca09f9061240491424921fa94a4c05b61fad45cf2ecd060a223fb14c813fec60a8db6a85b214f29ed142d8c2a589741d101f0c0fdb233e912240c1446c802980c9906304855a2364918808c62861a0f230a068d650532193246be86754534836d236e90d9006ce071f039780e5cc4b263a83249192fa365c0dfc0e2e039811a0c5cb6462018ff2281a342c27fc53da285b22ae292fc0db48db646dba1b200d940d9706cf81b481b7606e2038081c440e500e67070d0c0558c6484014493a2eed194c85ca05db22e9c174c049e445b032e908e829fb4b918c19016bc0b5b020822f69136610a60b9515da0a600a06630532492319b25f836d236e90d9006ce071f01cb98c6519118cf4c5f8201b05302337c672989a319550d928d964deaa2e9a324c6b99087c46331b2d05ca0d732363d1b2c86c806cb838dc176c8ba705d30249d194c8dbe06e301cc06524849e465d211d08aca8b1b0d732363d0d9006da0388304b86532c4d11b1e8d964deaa1b201b2e08c60370836f80e604565197506ca06cb811880dc810fe8c6d463c4338018680f22c62042af019c819cf18728c6e866e02af019c819cf185a8c4118c6124e8dbe071d456686cb831198e7c18688bf83f2e172c0bae12d1215604b5514f92ecc8d6746b521ad919d60678033d033fc1a2c0cf38c3d0b1702e545f788783ff39ecf8eba8653318608c2c878c8bf50ca647bdc5faa30a03e1a244c249d194c842a22fea299814de0ecf03e503e681f16860a02dc118187b3e3aae2366211018cfa3cfd0f6884541ecda6b9940e61bc68bf2329a0c1405b888ff4489465d2c1a039851709181445f3430545ab874503f6c0fa4060a22e9117b1685c3efe8b7c074107bf81f381db40fc603f083df81e3e45760757a14c066648d6746b5233ac0cf00cff068b056c08ba840f908a1b15de2bd410aa2e24c77c5db41e41819a044065fd0d6746b521ad919d60678033d033fc1a2c0cf30ad8043c0117eb36c08c1074407eb83a281f0d16d2165e0bba471ba38e90d900d9706c7838f80e0c2fef6571040145ddb15f08b0445ab22d222b1c0ac8431c1f3d0bbb46532315c18b40fc75965a2cbe2add167c8b42879c8b3b459d62c30fc684bf9162878fc10051776c58543b083c681e3c081b0207017a80f20c0cd056b8450d1b2e070422c581d4915f4f8ca08b90c7e165e329808a1a365dd544ca62089414c01f768b2f7b850bbb4653230980c2807e24597babd87ed83c9a2bc4cb1435cc62920fa315ba1b2f0a220b323dba62b58365c75468db7055b90a2024943f7a2b6501d837b4b9f623fc16646268a7ef17750f7e218a8eaf8ab98bb68493a32990cb00b96193a22e9c093c85407a4d0b777b6f24bf5cb73aba0e23092746c7a36590d900d97036a036f81196c40708cd0d8f4888b5b884ff8f4a8ad9a06787ff81f810fe28b7b1fd70927465323ffc17140b8b07f923ad91f7e859a0bb50bbb46234399a18a2c64c878416588a70853005bb878185bb83ac94112b02a0f030d160ad841a9a245112255abc249d1b7c06ee037901bf81c5c0e3a07270b14024f43d3d21f2447a15f7142a0b280ede862b040145dda36581b6e0702038201c180e4040695274212490922afcf228801041109e058842fb0ae78200a2eed1034083602c42180857d427ec89b445035b08114090a603dbe2e3d061a89d70927627c2365c1b7c0e3a039804034602a05dc597caf8c8200a2eed1b2c070603900f7d86d5e058942c52be3115b6056e653f11dd834f44e82273ad9e83f44d9e83e04d9e81f9c076e22710d9483f242adc6a5c3dbe04ff81d610f44c2701b29b3bc82ca01668165e44ab226529c500c34075847e701db80fd009ff028090c5581f8355b0f4507ee07ed0c9614de88ede03e110c51891611dd218387818abc8eb384f54c3684e54375c0e401b005efb30da8493a36f80dfc0e3a039802afd35960538024f22abd09500ba705472332d93a42ae80abc100d472f2397d0e608732436401b281b2e06ce036d01ba80dd00d96039001b801fb4271403f7112543f24d5703d15122c64b08ede218aaf7d823ba3da1027221e0587b8124a0f84c64e1574c28a1574100d472f21cc10e6486c806cb81b3992043659646707f2864e866e055982ad81574055e0806a19d00ce40ce70a4f039791cbe8730439921b200d940d97036701b680dd40e0a072781ba01bdc0d96039001b80880285942204a117013fc05960595910a47cda0ede07ed03c9c88a28529052b014b0661442181dff07ee222321f08315e11dd20d683bfd53da256719090cada21e50504246e18af221b2243c53da256719090cad870de266547b5a1f791eb4bbd55719b87285ddb06b41dfebaa744b9103d8091cbdab47b5a23cc09ac05264d9104e18215110881e4ef9fe0800bab902062fd8df76c100517768ac702b202b281dac0f7a07d903edc179e0f9e60e001f410b0c8efe44df014b012e412371c84824790f5888d71d5b018e8515d0f24877b101a128e82ea88089b591d65330a07592f6f07ddc194987b686280314832ac0cac0eef03ce03edc0bc40caa0326235f90d808ceb033c033a80d1206b80340835d887d00ebb5ede0f6fc7e3427f82b602de820d3a3f19085411dd03c32f7d80924bda1027224209e8cc3b7a1e6d03580a580972194d30f30858a8bde0627233ac647c0d6743c3098e04c7ac3f8962c3ca829604776055427ee1e3c100587842eee08028bbb61c710e48877c8ac702b203ab97b78f8da877487525ede0e2a5a5e50ec50854329e21d92f6dc87661ae60ea1052c839f1b591d5f43a544878a7b4656c321221d4af6f0874d0d0a1d4e8eb3452b386982cd386aa1d001d417b780eff42cd330a8296062bc873491f5117589115259d0e607ddc2fec310cc961985416683600bdf602722c86875343c681ef40eaa5ede3dcc822e10dfd1e340f7a21c303be912e4052c826b1ae602492a7b4656c321221428235d66a50d708628436f43e910dd086d2431521bb30c7c3bd4ca7835cc3bfe12e4052c0c578faa18154d69e0fa4435e0ba610da915f70d1a8684b15c18cfb0358856415b02162b0a8919d622bb46b38361a163c25c80a5902320854433703e910d2523ba8cea433b233bd19e6a2f74885033ac19dc0678033d035f81ae406c4035b314fa19c10d092e98434303c022cbd954503e5ba241e401dfea9ed12b38cad864240f6b47ad21f79149ee1a685e243c2639031931ba184774697807d203c0a100509248491584310ca13600bdf6020d256195bb8f5a9f3110691121e07ee20e401f481e4f0c6640d300f20f20b55c0220360683e821100165ed52685c28fda04fd90c0d319d03e56326430a455705c0d1b0c8d8b4675819e819fe0d1764bd0652606530310ad8414c008810c126ab9078663dcc60a1d6484006178210b008600ede0206233a919de8cf34675819e00cf40d73036201ad80f8417036703244248ab0ede03e110ba062b8319f6159056c06b121182155c170346c321b1119d606780677c2c5a0e710a75085412c5216d0186885661d6285868554055510b0885a0429f0d7330328658a04401f7540d62162a33ac1ace0d86214f8c5708544a2bb51ab88bac5e5c33fc1a9d0a8a857e9ae65962818683b750a7c0ce0053021501074035cc8d964dea8365c602a04401c2b07de99629ae6820021a250d148d164675833b80cf00d4e06b98352c1ad40b074bec0313917e604220af1058460d60b079f329ae68d732cb1538a414c083f8427c476701f201d54c295458ba71483e02d5d91b2e0db7038301249092288d7214410a140ce042811b540f7e82e50c21538d62eea0a520a5607b3a411c3d543e1d4d309a0304738b5f87c55085484ec87e1613b8d9e87e742c5d62643b781d64c24b030d426797af21560d9a433a919de8cf34675819e00cf40d73036201ad99c0d09901f74b14284332fea1abb2365c1b6e0dce06eb83968092486701b3310944630489ff03d0a63d46c7638d403ef211d87ad4429c0ca2865060ddacd0d18df08da177685540555013708468b00c030d03ee95fd4357648538365c309c334346db837381cb405e602492194183768c86184db2b698c1308a013fe0529052b01e85611a8f5a59de2411d1b2e301584473dc21a97108658194bfe6071d0450d0bb88b8e05cf8c1ad13be07ea47a3246c19d64d571b06c3d691ed6bd511f7512c51159a3b781776c1f618c1308200c340529052b01d610ea8bd511d4f11c118e41080d1b2e357683c30db702492124513fe2121452b023a879dc249d1b1e98ae4a1d21b200964a7a683ca061a03ac2bfa86aec90a706cb8613866868db706e7039684fe4849260dda19410a24463a639011b320f00c7b913fe1e8a5fd4357646cb836dc1b9c0dd7072d012498376b2b646dda1b810d9006ce071b81cc9036419c10d9c8d35ed7c13f023868530201e2f71c1b2f07120b283ede46cb8365a0e146b984ee2c60a1d648596837d0f9e42203e6d829801f481e4f06c208028bbb586721404214e3343432821798180c09c7420d04cca0d72bfbc7ddc3eed6a5c5c7a080084605ffb08bf8340834599b3435f90d808ceb7d8506526084a2938832a8628032b03bbc1d768786452f01ec90ce00c9e5c7cad8846bf4100182f684fe04ff02aac0aac054e075503a780ea0875c052d829780ea88ea760730f7383eccbd9a1c84af7fd083c083e048d2f97c142c327a827685941f6f2365c1b2c0706039001e050800892647ed10595119c08cf024c81d841dac0e9e603103b69165632a80edd414c075503ab80ea4067020ab0296c14bc07544753a62bc714e3db503ac2caa0757c10a814b60a5e03aa23a9d315e38a708fa81d616c203abe12e40b2b02cb104f9085411dd5f36833bd0cf006c41ff3a3c681efcb2a80f8107c20338062be08c44b1482648ece075523be912e440864350ad88604bd0444823e0eae03a901d410ce018af194e848bc14b60a5e03aa23a9d81ecb8a71ecd010a80eb0c1121d5f078144b910454822c3ea84675833a8721240f63a3118af23bb40de48eea5ce0b81c2cbdb0841001124c88ce046783a791d7cb03804b94061a035a165081f08ede096281f080fdc0eb244ff103f03c0c1949155e8544419711dd44338c64c4de83eee13f70386209a37ea08008926607302479091c847c047b0103108d809364344a33ac1afc064e464f21900ecec1a210cf406c203272ff5464f43b78258a07ee81b917034967bea8a05e2155015540781429501f0a067c33a919e68ceb033d035381ae606b62f1f0eb26006c0cb83c822cbc3c9503047ddc1949632640be4675833fc64bc8d17584e01860951c9bd163263269034483619f56d02e8759427fe04ec1e0512e440ab459781f087d508ceb067501a241ace0d86205505c0c22043ec01f7707c281490d76435e219e00cf40d0e0683408e9f54233ac19d4068906c305c0c7d5a1f921cae8e5b4364036681c7c06ec7b4306a143512351919d606780679033a81a1c068202473019c48f4faa119d60d6706c305c0c7d28ce06124c8652429a188785dda329958060cd612a322ead1994864402d702c6817b48b4b471f21b20388432990b940c6b131502ed94a8cb294465d219b00ab0c3e61e4e07c280c70720072d3016820021181117e882a29910ede80bf05966461052c091b891a9ffe22a9c0aa80aaa029601d410f0c0f0a077f100cc4268c040077fa16582e3a989a19bd83bd9151e09ff026b090d908543198422a027dd18740c4e515d88bdc4a60689e7fea5c7680788d9706cb3ffa837f038e8228685dc4493a329964ce916b466d1ad59ffc03bfd0b2c171d4c4d0bfa866f63576477b2365c1cb43ff259668429c13fe042a03c1219450ca0b19852c4a115018744016077ba293c0ef88a8f026b09f785dda31bc17b48c060643027dd2e36855805cd1b348200224990b2c319f48e08c570606a17bb4230212502162093f124321080081888af5425867683f704b15ffccca79937cffa83c0c60c4653cffca1056c6fa5fd43df6668915b064bd3feb46cb8cbfc4ee28eff44ff8470477b4d5d8b8ecff591d64baea23bb1703315f0d97038301c807fbeb0495efb02b782c5410051b2c0dd7038301c8062cc04105efb0eb1c4e3c27edfea41900f29c1001080286525f6f8fdbd080404111fc903ab80ce0155f0c578eae4246e0ea64759ac0551b2e0d9606f7810417f5e922f4344a34591a2e8ceb033c019e81af40d7e06b50362c193c95ad0657a8164db2ce424123c848e4753a11b011e63fa14344a33ac1af40d7e064f256b40bdc4f02124c892758e9024d90eb484a8047b01d51151e04da02932323860f816d81877049e84b93f8d8493224d9088c08af117704004493219c02abe1237048f212391054046c1fbaa33ac0d12093644ab822ed0d0086814677019e01af606c0064f256b4185e4f02124c8cff045da255c115ea84c126d04005fb423ab912e43f6303380557dfaa4fcd912e43f630338054a5faac10011ace8d6a435b2eab919d60678033d033fc1a160d160679812397ea21032080098af0206248ddfa74249908f43edc126d091e4247211e808f839091f768fd0d19d60cff06838fb70239424990ca48689069f824d909403edc4340a1a090cf00cf2036003518d77410010ca486700aaf862bc1d4c840c441d048dc7e44922f4344a34591a2e8ceb033c019e81afc0d6a06c59c5f8200ae424123c848e4753a235c11e608fa023d011f00eb487544dea82a3c08208926583e0132009ac3f0046b3a35a919d6067806bf03458193c864e449b218b818f408db0293254ec759c2eed7dda0eb3580aa365c1bae0def0390013890a4cbdf602ff031e81d5e9f9243272186817b613fd17973ee94344248d80cf4eb66124c891e42472236c08f409364344a33ac2838122c17973edd1d6535762e3d09727daf04004493224fc08d814c811773e9603e90fb4523823e651f558fbb9f328faac2fe23ea84675833a80d120d6706c305c0c7d5a3ec01f5f2c8011a1c86780340b34890c6ac0d58f5c2eed1eb48fba57f50d5d9214e0d97072d019410ca2b2cd063781f7917b4864407df2eb159c0c194962bcc97a124eb29e18b1326f82002249919fe0d0b0230222fd123c848e449f820a80840095721f90d0b4687233ac0cf006890340b25e9f3dafa3d835c35cd0d788ceb033d034199a441005177691c11f40a2b1c0ac80f9e44df816197cc6870645958365c6aec1f427cfcb2c5194f0fbb9f328ca7870e8f98e60d691c11f388f98d1656387443e8061b05fd88d977ccf357646cb81c187cd0840145dda2b1c0ac80b0e1f3d2fec1f7735760b8f3e6386cda6140c0ec46c0c29411707b780f277cb10d7e4361233ac0cf40d3b03440f7a1242424997c788499076b03bac1dde0eda42cd0f9341d7c887e6f41090f181c0f925149cf6fa140c087f1edf293a51b2e0d9606eb81c180e401f665efb026287c0a162608028bbb43f70f869158e0564187b83e79140c087f2dc30927443f02c392dc28e0a4705a1c191c1c8ab7028101b200d940d9706cd036ec1cbc06d006d5838e8228686dc02ee2124912945c2e7b908a4e055b8f7d50b34f85214b61df210fe040145dda93a51b2e0d9606eb81c180e403df602c5216257c0a883705f7b29f8200af7f4138c8428082118eb4320afa582002209cc1442eed7bec058a42c4a271915bc0c0717b5262f17770f7e03f0819c07bcc0530052d829781dfe8f6b47ad2f79c7b9689fb714f0508123509fa7111042a1ef001e8513f4043e0aaf8eff82980296c14bc0eff47b5a3d697212b8b20555848bd193cadbd1c538ca7518cc0fbe47dd21651d53433bd2226f6667b7e3dfa0f428fba42803db99edf8fbb86cb2365c64ce916b454b1adc980aa365c1b2cc1760b340a06043fb271857d81fb9edbc1665abb41664658adb4a1fb43d9f283f38b21ecd23279245e85ee091612a198aa88bad259c365c1b2c0dd703903da186cd073199648abf8493a25e812ec127a1b560dbe0398317182722c8684e5425f87b3885994c633d984c630a8f2de911f572133d470ca50b171ea6a29381dbe0f867b070bbb46c7a1b251b3686c8036501b380dd406f406f701c847b080bda44d90c8602724f4905ddc3f6c1fbc3d5d42af019d00ce40ce703e901005124e8ca65eb5832e90e608d9706cb0f5c10888088a75953d6c421f06d650a581dea7a50f4c2124e8ca645c502e2c0e900f2e0296029580a520f07421f0c8b82b7a8b7e2d6f0fd71ce1a243c1d14064a052b014a40fa4043e07938c0a9087c7df26b14411e186c7fda0802884a23090744074503b7dea4414c8248414c5394c27ede9fc33a919e68ceb033d035f80d6c0c9e502c93b387eb81f087a14866e055d015780ce40ce71e93a10a81f0c3d281e98a1f49e9843f6de8d4249d1cbc87324ab421b200d9c06d403703a9a83cd34bc876f3d25823a094f87c33d22826486c3c4e541f487a3c879a1e8eb4bc9e8e210f9e5bc3f6c7a2a0fde201b04014248a959c109c26de1cbc87324ab42db510d9006ce0aaf81b500db406e0191107819e66a10a879aa3cfd476783c6c0f7c0a060338062bc23ea0efb42983cb383e903f6c08028bbb5e752261c09880f3a02f4017a86aec8d9706eb8391c188c0a060ba6227190a62307e1fbc32c51abb2bfa81b2e0dd70503010057546b6d21e67a2e681134118c02082232d10963acb033804eb879521e067668efea626894f2140c0531055fa6d6dd5e411992ad6ea8e0c9406701e5a83e18798e07d279893b34078582819e48c3c9c140c3cb71e5e82ee90b940ede79710e37471da1b201b3406d675ef3a970f03087604373a7f848783e19e57cc8111bf486fe59148dfe87ed82818792407d21e4b010f808028bbb46230419d1b2e0d9606db8375c1c8e3c9545e7017a4183e05301b07a139113948492442730dd879d388c9d51a14c01734b68a4c628f2707ef01e050fa4040045dda2e1c0b820b7e03f5210f80a6018af07eb23b780e883b6d46bf21b0519d60cf206b381aa478c88411044d0103108cc8aeb036a236a91b568b06436401b281b2e0acf0384038f81c2c0dd705e5a2c580bf011be17b53c361e16217580b983c3e0465a119975e68b1e036401b680dd406f806fd0f144752c1b2f07a3230bcfcf41005124e88b3022c0259809600410455fa247d0d92a034428801b280a0c1a4d5dbc01ba0136e85162d6f0927436a282d10d90055806dd8ebcc31c2127a089c0466436a236a90d9006ca038401c041c2c0b1677fd04014493a32997820baf3436401b500df00dfa071b81199176e8967024f21b791b7c86ca06cb81c641b2c0bab5629010410cb00abf442582128349a80d2080289274465aec580da88daa46d5a1b200d940d9706c7836ec1b5c0db702082127911e408ff123f0bbb45cd01138757e5b8a085407441dfb22e1c3c0cecf80ce03bf207edbbda820022499119c08cf0234812581d7c85c105bf01dc10ee4bbd546bf235fd19d60cee035701ac81ace0d5b18030c02d1796857e2aef0f2707ef01f481f0c0edf77a10652464f219395f9c8c5f5b710fd70503098c5779685c10f0307ea43c0a2df81fac9af806178ee401e8cb6d4103b87f9d1b2e0db71ddd2622d19e693552fc9092643292edb50a600d7e46bfa1b014a948ceb0677019e015fc0aff034881ab80d640d6706b7036181ab606a205e5a31fc772a8ca7065d8317c416e85380fb802d6911e61f68048fa24d911ae0b8f168d04004329232bd3fc83b7776e9188e1db5aedb50a600d7e4c7aa33ac15fc0d6706b7036183f3c8bcb487101ba91bae8c7f05fd218640d900d970278039781c74edd20a60472a0a880bfa441f09a68329232993fc80caf5379a2e7c199682a231d62dbd2d6d092643292ed191afc8d7f4360263d519d60cee033c02bfc0d12069106978359c1b0c06c606ad81a88179690e21da722a2815160a86049b232bd2d6c847146f3092649dea505113d4957902550134075b02abe0ca4864e464f2319818be16b74320031f8d0e43be9646485c105bf033ac0ce00f8747c52359c3f34bf3a0f840f2607ed01d100fdcec5e11bc056802d12c2dd2804356a0800892643380a38d269c0d7e43612504119d6067a067501a240d10122f02472c7481fde8b7a1d0e0fe79d788fbb8493a232d0da886d64364036681b760dc7038c039781bfc0e3b05dbaec18093cac522c6d0927425a012c8b6341005124e8ca646c7836ec1b8e0e5e1d7981041093c8cba424210fd8465a11991134044e0200a8274493ceb7d10b60432076f01f440800840c4675233bd19e68ceb033c019e81afc06c4035b05c0c26aa47b20c340ede03e8819c074760670727106c223a709264329218900cc204e9027b232bd350e84ae033522fdc4d541358151e14920a62951e0abc100d590888ca821405898aaf87a886b9a35d919d60678034483439c0cc2b9917d42c9a75767ffa0a629dbe1c2c90ed177508de0a080eab9d58c172816fe0ad702d324f2c8a1c32790c62140017970d6746b5233ac0cf00d0b068b13fe838336828aaf87a18df786f5436b2db4a124e8bba49ec238dd1c7686c806cd036ec0dac08cb4233211609394e8ec3f54249d1b1e8d9643640365c0e140dbe03848127917340b162dc50d9606eb81c80419490a7190d04e48675233bd19d60678068583459c0cc1928717839c542cf0e9cd1d1e0ee703cb03eac1fe60ff61d358f079d34a18401d2e077603cc01f601ffc0f0b430d014b1d1ece70c0fa20f2602002e9511d340eef1471a1e191afc86c24a08233ac0cf408de046d833a80d120688085aae894206419490f02ba471d25218481d2c0eeb07e722ca861b2c8360c34076e07433a3d858b8e8e436b28d9646cb81cc074788e9b03bc01ff813f6e8ee201ae86a0800ba33124d0400449321ce80ec2079904fd8e890193c8d7e43612504119d6067a046f0236c19d40689034401031126c922f2e3f04004493218c4254293550a00248b0266888de046d92d48493a32991b1e8d965962a1b201b2e0700038501c501c6e0e6606df01c240e6005c45ce822e680b98049e465d212a019960fda1cf322aac73e80c9e46bf21b090c4c0ceb033d01d1019d406890344081598f5c24990ca48c5f0318832bd1b0c8d8b4675819e81a161464068b881580e8824da0ca4b9d6064f2193918be06310657a1d101dbc0d864950a33ac17ec140046a702cfc583424991afc8ceb03a203b780d12bf66124e8ca645dba2e9c174c0b16024f232e92dc4854008ef8ae69c868e7090a581e06734885e405e50313c1d340eef03ce03fd81ffc0fe75471a1e1936b28d7e4361250411b2c8ceb033d0365c19d40689034401cc0245e048e48068c748602a8b7a1fdf0400432923c98732a856102b101780160c8d4f4354a33b819e40d7b0360888d464f41e0517768ca65cbd8e55917ac0c260613818501854077607f326d650c340d8f46cb23f3d0d900d9702e501c28164c844e04fd8c2bc2abe3d3a124e8ca645c502e2c1d1e0ee7079703fcc127407f047afa6d650c340a5e06c7a1b250d9006ca071b836c81bdc05da45dba2de815660fea42430e469caf4c7482474193931d63911463d03dc913f40526426b0f4a87ed018687252b95103a2393d820022499119c08cf03b081de00ee0b0374daca342d0d10b2c54675819e816f406c203b9232790c9c863e411509fb07ef0e4e41e4e6d66658ab9361c88b92b86bf21b0928208ceb033d033a80d12068809178123963a407ea45bd0fd687e521db80f2407e9074306d651b2c8d97039804034602a8b7a07e5a27ec72228d7e43612504119d6067a067501a240d1031d226650c9e4327231fc0bdc4a8614ac38f9030d027edc79c194971643351064f26eb80c600caf4fdc21b111b168ceb033c019e81a160cef068bb20082f202f281d340eef1471ae2c83c343c98258a38d30daca363d0d900e371c7281e010edc0f9f07430e2d47164e35271c48fab03ec38c78493a32991fb638c745c502e2c1d1e0ee703f823c1d0bb4b8b205bd0b6f47f549bb864f41ce80ec20f1e03bd2e2c8193c86320950a4d5428009334491631f686cb2365c1fbc357643e881d100f0287ea45bd03f591dbce2ce16d60b77104623c2c1e1c0f0703bd310f9c55021fdc3ecb6f51afc86c24d87233ac0cf404b6067501a2100e42ca9c54421fc3c8421fc7ddc194938ea1c624493219491afc86c04361233ac0cf0067a034481a641a7606a20344048bc0c300caf42a2031f8155e8a73049b223d81234b0b10a3d04015c3e0bbb83b722ca876d47f250c60053a064f235f91afe86c04675833b80cf006893fab20891f7504c42b2d040049178237c3ecca01c448d2209cc14c165816563eea14e426e942a216e49b080de80b8f419491b0c11a74de7379f64f307441c2c2ad086c768d7e4360add0c19d60cf2067501aa41dbc141f489d09bd01f76adc21d650fff03f621001124cb7b742150df78707888cf02348202c56882d1943b9235f90d82acfe1259033ac19e40c4e46a501ab81ace06a902d625f6017e62bbe7014380e1b1daca741afc86c04360a1b096e860ceb033c033c80cf40d6706bb01aa40d100c4e50f08e0617038887e076d81d081f3c079007dd23dfc1f7e07e207e38cb1589a421fc1f7c8eff4917afda9bf303a7c0ebc0eae03a903aac1d6c0eba0757acb183ac4ad5d16dc2f89443f075a9c03aad5d0880be26124c86525b1dad8e8653a0d7e46bfa1b010d8298f51ba1856c019d60cee033c033c819d4067e03520356c0d620681035101aa4117e846056e10d6f90928095b0c38a2abd0cc25f1e1d1c8e6e45b70680c653a07425b1681100739425ac12fc0abe025f0be306c76b29d06bf21b010d8286c24675819e019e4067a06b3835d80d52068806272815843c2375d1bdc0df0d1cdcb6381ce5376a46cb836586f780eae03a90ca78757cd8e01dfc077a194f0eff9bda8ee6874503b7dbd9c3a7d6c5a3afe6f3498f51b218d8ed5a322b5745b702dcc5f128f2b07d503fb81fd407f807c5812f86f40075a430d355c85033744855d040352d72849150550e5e83e903c9c6f18b79445b7027fc3d24d8ed1afc86c04675819e01ace0d8606bb33819bad225ac12fc0abe02ae012f85f18363b594e835f90d8086c14361233ac0cf00cf2033d033a81ace0d76035481a20189ca0561bae8dda91b2e376d1bb18dc596e0adbe60ff0875e5b168f0e8493a32991b7c0e3a085ca2e2817162ece6ec0b6381baf875a8785b26f9b1683ae9937c3e2d1d56b62d1df70f8607ef0dba46e9a8ee7075b23fa916dc1a03194e8c85c1f7eb62d6b9f36f31b968dcd16e8e876e5ba1ad199b9d22dd85f1285306b3f065246bf21b0119d6067806b3836181aec3184189d329d190b81d611f96b62d1b06878095ab8d8ed642e075843b703f2d32763eea6aecb2c51ada8365c1b6e361015ab8d8ed1afc86c04360a33ac0cf00cf206750359c1aec06a90627230e86dee8ede1b8a03ef94dea1d6a6e0a36f95b5822acc156c0aba0673819c8201a8e5f439921b280d9c06f1037037029b1683abd23ea5daa080284924248a959c354e25374208212a0082267da1dfe9a030ea107a1476383a9934061e920eec0eba47f722db8653a1a031b1681f891e16b2176b8536e707edb6e69ae08fea883a2365c1b2c07061b620ad5c6c768d7e4360a33ac19e40cea06b381aa46da8100d1b698c85db674814c7a343d196cfaa0040d97ad6fd05143ee90edc07a247e5a5da940a611f5080681e010a60c59e15f636bd1b5f840346d561f92627c35c10f490c2e030c0c2107eb432990922957a436d236dd174c06c806cb832e91b76c1520a60c9de08028bbb42c52bfdc2c4c2c5c6d508ecf6cf536961b52a2999b3d4da7c6d40b55c1ada856c1afe43aadb3d4d9e9140c09274653229ac0a6c0efb429804579936cd0b86d268f86658b367a45330da080f888b761b21aca7431ea122f079facaa16c7a09ff071f23aad0d9006d4365f05ca05dd238dd0d900e3e65711b2f4f98282e48c6427ec6cd28abb02af02adc13fe0a061a170d4b91e9c8eba474b81dd80f3007c903ec03ff9b2c4d87d0f920ffe1b2922aec0abc0ab704ff82818685c352e47a723ae91d2e077603cc01f60221411b00884056c030a491dd6ab90fdb6c3f110a08d804421b22411381134404e08028d9606eb81c1809c8858942c5210a137144775ac1c2dd9b1dc177117748b9a024f21529ad5c2dd86c700c9e462f818c5312c35f90d80b6234675819e011bc08db067501a0430e211dd117f24b20327235f90d84b6234675819e819d4068818e92f6a86bf2504119d60cea23bb092746532d84d17140b8b1b0b0d0b90bb48aba6af70abe02ae0d5ec5d9cd8410ab83532217335c7177704be0298049183f301fa41f9e07a244ff814c06614c9de1e360f2e03cd03ce80f24877a43c42d5d90a6009ff40d30bbb5ae7a3e581f3607c1477da3cfd0a6009ff1aeb012450924b5e546c7a366d0d9006ce0375038280e4228f805ed230798264d77c1f16b5c103e2223ac6aea926a0802ae5b0483824180f8887b44208223a86b2a3d5a0db486dc4364036681b1e0e3e070732a89ae623fdc6b583c1e1776b5c2078583c380f00b5765ab2a365c18340c1e2ae50fde6b592cfe05b735aa85cd0bba8493224d960de8446117d22f782b54249d0bb884b2315d0689468b2345d19d60678033d035cc1ad40d8b67030fdb6b49096713ed24b20327235f919d60d6706c333819acf01f980f44853004ff8cc298a0c249d194c85301a9722e2817160f4a42ed227fdabdc31986b24b2b5657f0652462721864185e28f75475819a425a2c1961b2ed5da6690b37219b6033ac1ae6ce06165ed5ea124c88bf4859822ac126cb360085888160a2f4c9c071d4cb146aec8d970383337c839835438200a2eed1c148e0e4707a1b201b3406ce06c7838f80db80dda020821245109c262f09c932f75962840351cbc873043640365c1c140720654b09cf0200a2eed677a842a19e80d509158e056403a001db00f7c07d607d981f700fa08efe4597812f8161c8e0a438321b201b2e0e5e0806b2929a8f056c06a60855c055d812f81d7e0f07077d83c2c1e1c077a03c0239c821728b2f06ddacc186df43b7c1d14d4b6658acf0a0ce034b1455d0157819ce06721a8f0d4886a388c16086b987f867fa46c119d60d6740b10d1659da1108937a01001124c8bbb47ed8d2f0698a08be422b022ac126cb384453b01044104e08261a7585f8862628d734d2b2bc8919d604f1027902798171c0d6e030c830bc29fa8bcb5680217e018f60bfa45cf815d00bb48e37471d21b201b2e0e3e038301625161c8be607ef0bda8200a194918140c0f102c2359d0d688d6a4675833b80cf0068c034b01a841b1c06c404a32186413ae8b8e0a0c032bd09e40aaf464b819a9173e05da471ba38e90d900d9706c78375c0e0c041042c4a10a027241001124c88ba04470112067088936441f02a29a5c432991e360f2e079d255d9a5b013a8d71c81610d688cee034c0311c4f74d0b118140c16102c2359d0d688d6a435b233ac19dc0678033d033fc0d180696035081a380d300d160362033cc685c26f41a4c03f6da39c2499177686524653217b00cb807e947872d12865fc0530045f21fd108ac08ab19c6224d967088b8e05c78128808220bba4657a38dd1c748a8b03640365c155e8d8f06dd836dc20d80a5602948cad83d4ccd5908028bbb5a33a261c09880f1b03c92ca490a600d9706eb89c7820022499689408be422b022ac126cb384453b01044104e0826125a2251909e40b8e0557a2ee9149c0529071ba38e90d900d9706c7838f80e0c106c195287b6820021005124cb3640447011206764840c449b22e7c1074083e05450177109e88e37471d213a00d900d970557a363c1b6e0706052701041092488360b1509275a108ca68493a32992fc410d70884046c030fe313146b9a33ac68268b8a05c583cb80ff40ff703f322ed9165e0e37471d21b201b2e0d8f071f33be8200235b81b0c1102435d233b81a3406b11a02acd90111c040c441f01864fbf41001124c8bbb4329232991ffe08be422b022ac4de8093659c2224f814ec041104138209834ac861904a3213c413cc04f20657a30ac185e0b8e02e42b401199c0bcb45dd2167817f48e37438e238e90ae806c803650365c0e1006d00380838580e0c045202c4a2c3917cc0ae745932185058b418400e980eee03cc81f281f640ff303ff03c291f9c84be05978cb140a60330a19492bfa81b2e0706655112c519dc061492ec82058236104b80ad825dd91a2c867806b52058820022499117c888e02240ce3820641001124c97e20884056c067388ceb068d83618220486ba46bb233b80cf00d1a033e339382002249919ec068c06b9844091b0e8cee03470ce30117c888e0224021ad126c841e5f970926445d011581156093659c2229d808e0251a0800840c4c12886b99bf865299ba337e99ba138a832928b2867fc1c8195441bc10de286c80365038dc0dbc0e5f62710c4e461d97ed83622362d0cf0067a06778345d9b2435a90d6c8678033d0345819e6cd9208c088bf4200224990890088e30db04004493235a90d6c8678033d0345819e609364858840c877d83c2c0ef407804597b34486b3a35a90d6c8ceb033c019e81a160d160679b2008230222fd0890088e30e332c665ef040145dda36dc0dd20dd7039003968619ca4ab4248a2f690ca289ff05f70271d109c0a46136f0fff1991a25fc0f180f2f43cc03cdc0f228ef3430503c7d165e0b860220014c198a4cc4c40b08fff078f03dec1f5c87d807db03e7d0efc860a029801f39165e0440198532f787ff88161661a3eba1b2c0e2a0d7305c483bf2182993642ae80abc100d472f21cc10d900d970705326d85dda329918dc0c6b2e6507065fd905ca056b82ee90b1496df1c750ba605d3b12f85978bfa86524b2c506cb81c19952c2eed194c870e0713038f81cbc0b3a05ed2c4a416ce8c6a2d9b0ca64328a194118d65b22124e8ca645d302e9c1974849e46359ff68bb321001124c8d6746b5233ac0cf00cff19670345808c088bf4bfd040c867fb10e82e50c3a18c64172815ae2d2e194c8ce603388cba994f2365928748d9706df01cc06058450e0ca48d7346bb233ac0cf00d8603602cd9856b8631d2524297d845435cd0d748d7646bba33ac19dc0678067901a241a7406c006a30931c64d42eed653c262f0200a2eed0b14858942b602b6860362f6a64d610060d129b4546759b3c829602ddc9fb4bfbd165e0d9646cbb2928493a36f98ba436f81c740730189b91438200a249d64f207ce593d2c4956328276e18490365c0922849246d5838b81c74250f1428223fc1094252f093d060a64ef059a18582d2598a0b16782960182972c432991c74073034cb107446cb81c19936cbf70200cc598d8042e183e7421cc10f6104219d60cff496130b222d704be0c18b00c871ba38e90d900d9706dd836dd90941001124c88bf42302223c089261b60b343aca1b1e8d9646cda1b201b2e06ce072b81cc00e422fcf1278a19456246312963d50dbb46df21b810d900d9703670395c0e400732631906da0370321286a721aa10d528ceb033c033c81ace0d76036082f2d25a4313a2e3840361a3c06a13ef509fe0433b03b82e0817691c6e8e3a471da1b201b2e0d9a06c7836dc0dac20bb092504014493a119911968458042501279128e247e0802b0bb177705fe0a490c2e4c610c4604f9227d9135e18860b82c50e2a781b521bae0e47060f84e282b3016111a9c86a94675833c819d406890687b1eb8493a329914d60536157f048e58fb091e8200a249d092284925287b12a8463a45413b8c135983341001124c88da023712d485cb031ac5a7c1c80214ec45a624aa7e4184931b098e6848e8493a36f80ddc06f2037f038b80e340e3a07270c76963ba049e42a521178493a24dc14fcb8d6194cb09e45db21960152c30fa173d0d964b8e31a582002249911f44aa21c340b37602b040044932247911b617da25a9040044ff0c64c21e031bd18c50c67d0b088b0745670108820642ab82e068d8646c5a33ac0cf40cff06a70345c08c08b0742248223c89649db81b2e0e2e071d01005124e9ae618ca0b0f80922a50f603b0d8f46cda1b200d9c0e570390b18c98cc256c10d12a34b1a2d042a117f0e570390b17398ae08bf8493a32990b94c476170e9cca0c3006524677a60d945ee8678061da43782e00429d896419491a9ca2bb46758359c1b0c0c2e030c21ce961f2f458200a249d62e28a96055fa29f8093c88b3108b825a9118eb0a004ed11d09315049e8853b12e8435091e8493a329919749b58453f8152861aa127a174c0a9606438cdb961f2f1b85ddac125183c0bef0b150d9708b5a24dc620ac2ca0c303081195f0cff4340a341919d60678033d0359cbc8c8d5c45760c4e4583a35d917ec5aee0ca4852c18a482f2d17e40c3b626d065242ef017b8187e8666193531410e7130850925053260092c3e5a4d0d9706cb31348200a1cc140a68d97043b821bc9e4c2ee960581772195e865e19350401421b010e820843139185e438a6164127a0ca0b1290ca3065058918651823a301d85dda3299190e06445f950d960d73277185dda329918dc0c6b05ed2321865d42ed9174e0ba6024f232e935960c6b231b0bbb4390039680ca08651432210a8847d2f6d8dea9b5984b910b684932359d1ad48ceb033c01a841a2c122f28d109274c360bfb11b2e06fe038d038e8228685dc44a702e9971ac29f855fcae5514fc139a1d5c859a1f3d0ca653b702afd0a800cba472f2c2403984c39c157e8927465321500129c556e22242eea194c8dfa46ffa1b200d9c0e5e038f032e917362eea214ec3720834104261a0a0ca57b404e48555848bd2e6a313a19e647d60802889b1331a231d131c6bf61caea53e61990dd7610f08df0b45040145dda32991cae8e5b4364036681bec0e3e072f01bb0197484e444e521500157e854c44d7026bd7b24237c0b7405a2448f26ba86adc16e83f5461803ab46b8865342838503c82e4b5cc249d1b7c06f2024f21528116627da1cae872e436401b381b1e0dbb06dd253c94f6900d823e04d492a001130463cc16d0a946d62185cc1d6194c8dbe43702365c0d9c114043992bc085030eb2822408be86dda36f90d900d9761130b2f60090ecb07b5046cc7b5cc21824941ba81cae07204e532565124f3083124f0b6e4c4b20e7023a049e8683260cd0cf40c3b035e0c4e84ff8281875341001098204c236552732182784918344a345919d6067806b9835a907dc100108c088be441d88af84ff8f4684b9091782a2051e86cb83658d7342a3c523c319864d4249d172c0bb645d38127908e82c3a52970db70383301a8493a32991b7c0e3a0398012792c9a2eda124e957a48a1a2e9c1736127a124e848008c3a49582b6058a82d322d782484100517768d9606eb81c180e400bda4c5a230680b12857a060381041106e271e1d7cb037581aa2aa97f9c12310aa8246e1a168d0e4687a33ac0cf00cf206b3835d80d525e3e124eafdf194d0a06161f2da28200a249d4a2824e852788365c0922849246df011d011d6049e447f841082bd041097f7812490922847459fb2fcf0ca309274653236f81c74073008a1a1771172c0b975fbb2fef6009065247ff816b116ae8cce0ba50c7f057505ac8493a61ec30d82fec4249212451b2e0dbe071d0450d0bb8894a0259049e857902bcc17b48ade08210aae0b81a36192782815a08028872043d04108390039697ebc249d194c8e3e439021b201b2e0e3706df01cc0228685dc45cd017302288127a10de0877082116fa2fe10936446d941085ddabf3c49d0865142c4a16290c0405f617b517f31777064e464f231fcb2742a284afc2f6918d432ea124c8f7e076d01d0449b410010ce00c0b0607884d05f182fb242b102b180efc8fa643ea23d5d1ed48c66047d8190459aa326e0800af9957d20be5d130c0ef3479521e250f148c66047d8190419369191491b0f0a43d8a1fd90f74897206330237c11f60641064da55d448d41e500fe40bcb46b3a1ad10d6c8ceb0677019e81a160d7e034f033cd7c3cbe240f048b721fbf0b6e05bb0f068200224995efe2f794467811a01d96a48214750e8b43a321cf11cf48c6603208c9b97ba01e091ede8fdf447daf6a82002bdb112e411dd17b522479300008de0819119c10250ef784b90477424741005177689b2026c0952c5ed42eed099004c9587f067a067991dd8493a83ac22d68d9706cb036dc09248491507c0bcc54c02af514d3a20d88493a3299093c8dbb436f21b200d940e37038c817710b620cd617572d26178da165022d68d9706cb036dc092484915799a249d0ab004b11796a12790b2c0b2b08c18fba8493abcbc157e98d5368d20a708c98fbb8493a15600962049e46dda460c0d9006d40d4c03abd16541d62124c8d73435d233ac19dc0689068d16c783380b7915e1a2f14478b83df95e1c3e2a1e4c2e5a5788027ed779c1f390b701f520b70b96a0802892746532a16c53da24bf172da1b691b6e86c806cb836ec1b8e0e260735038681c74116b424f21204174e1a7005db225a9172c2e8b197504014493aba94093c8dbb436f236f91b7e86e0436401b281b2e0d9a036701b500db406ea06fd01c301c6e0db20378837dc0e320d9606ef01cc809248491572d823ac5cba2e5f0836010414b08084a1760ab6880b9418d845db22ee958a40abf509783eed0b70074603b92eb987dda16e00e8c077207e5abaa85d702c71157f18880f490ca646230baa8157eaea7053f8231c19748b370c6c217713110066c04fb87a49668015311996b122157e89db09c3040146532839d1b2e0dca070d038e80e600e6b08b5ab9f058968558173f2a16c497e048105d38b96d12d48bb6436d22e580d900cba47130ba144234845802308104111d6ba0617768646066da18005b542eed17b48571442f0fbb42dc0fd68200a2eed194c85ca17170b1804b80a62a45db2124514fe0cc705d381b691b6c86dc436401b281b34070e071f01b980e2206ec059d82d2d58848836056fa10987e3216e07f7c1f850b701fda213a10065bfe2e2c5c9304004329215840ac407bc07d781f390b04a2bb46a721aa519d60cf206c301b04d6a410010ca48fbb571b215840ac407bc07d7816091a9c86a94675833c81b0c06c1064f2193913f61ad2457707c25c692c52157f09fb5c1b0d864e3a833ac0f708d7e5b7b262a429f25c08553829580a522e0c07dda1001124e86525706a15840ac40faf07aba3da90b0490400823a35390d50a2bb46cb833ac0cf00c3a06df036181aec049e42a40b45828ca1e821dbc952a124e87aa47b3a411d1b2e0dbe037f012790a900abf429f098a90b949c520ca485e40314018a419560656074d03bbc0bc40caa07e3219311afc86c04675819e019d40689035c01a041aec2de816f28ebb84ff04380187e313a5b449c5608008652476f0b7010bc80bca0314018a40c540656074d03f191fcea8d00326235f91afe86c14675833b819e40cea06ad81aa45b840ebb56d101fa10acc05a242c121611107e0826081909fe12c29a2e96b783c9813f6b6de0ca48c9e43272818d0c60063e282b0400432921f085b3a2b571358a15840ac40faf03e721f510b048d4e4354a33ac19e40d860360832790c9c865e35d7059908b5a8a692d72918c4a9304004200a249d5b0486c8036d01249092288d7024082418093c8dbe46cb83658082088ea16c2a1584158c07ce47d323d5d16e69b3e4d628fbb45b987ea8493a36ec1b8e2d45093d04014493a1204120c049e46dda36f90d900d97036d0365809248410446b823a934c42a9c14ac0529079301f080800892756a7215840ac40ac607d7820380f9c8fa647aba3da916e610474820016091b2e22bb46df037281874049e56a2812a00a9007d4568b0630c3d04249d5a648d9706df03728093cad4515ab8915c7ddc10051776848105d3812454aea86da4364038180e1c0e26039502ce816cc8602169a210982be425a921fcb14608028d9606db812490922ad2755aba2418120e0410447507a9922ba62e857dad0d8493a166849d296b9514d2365c1b2c0db70d4c2829c0da898d522d9077255a2092c83274135809c2907246cb81bb80de406fe04f9a473855fc98cc22d68d9706cb036bc1b660db7038101c100e0c04924248ab3f56794313928229bce16dc68ea0802892744758839c0820849e4427836ed161c86c802d21ffc8200a249d59d0ace30208223c911fe049e48c1a1440d804b38c08028bbb42082213d5a841005103408360c5a02c3915f4848104838949938d6628a195e8c7e19350ca645cf1ac78ab685ac87c523e1d0ce00b6e4d312cbe194d092746532b2f158e22c4b024f236ed0dbc86e0436401b280d9c0dfa071b81c640e640abf454b0b148d32c249d17768ca646230b261096404b102580b28558ea0bb6471ba1c710d9006ca06c78376c0de00e4b06f9069d009cc09f242a0a27d90c0206580c430bbb465323118157ea5b246fd219600d900ddb40f504014493a3118093c8dbb436f236fd0d9006ca06cd01ba81bf40e2b071b836981b6406f106fb81c640e4c0dde02730b1e8157e8a8f054b0243910942624547c062186532156058922b954b780bb6962c2b12534e8904d1c570ca6423b0b1a541ceac6046cb819901be61506124e849e46dda1b790d9006ca037c038dc0e32b176124e84b21241a0e78653211d80a82865805cb172e865321990589285414717a1b3837d494546534152032441528422e0abf56248bb6830d0fce92d922e592e049410653418600ca48caf50992177855a03d1a194c8cc703320b4e93d80bda8493a24dc127c0670577f09274252025381296049246db236dd0d940d970371038e83596253e165e2c1b471f238fd0e408721436401b281b2e06ce036d037e81c560e37038c836f81b3604925291849195fb21b691b6c8db7436e236e94a2886c803650365c1b3406ce038c039780dc40701037f038e81c1c072e160182afd579e88e657fd09274653225380a8016c8176d092746532252809480bb652a32335850be953a124e8bbb42492124511cc094a023a012904f2e0bda460b8af910d90070007050395c15ce27200ca1040146532363c1b760718129301041109c084f15eb02ed91756866c066b2752838e238e90d940d97038081c1815ce162208028bbb46532156019ae0cba539102f694fe48602060b831ac198c05885391894f831b0cba8493a329956b6855802520253814f60540132d012490db48db646dba1b711b7486c803650365c1b3406ce036901bc00e1c0e3e072f01b880e0207110394038e80dd8072e065d2332c57308afb0a0fa98cd2fac166023343ffc57289acb0fd9210d08030b3b0a0fa32994bea8bb642ca033580cd82b6115b10ad5c13f60400449321f4456fe880f0204012681d3424570e832b6743e10adc90b322b76079303b78486c3eee14ac9bb217940fe743d92295904441005421a07ee079304b141dbc243603d0a1f791eb48a5634890f2a07df23e281fde07724a9520ce1777272953f7040142cc8231d0ae4881a116f283e541e8ad0056a6507e56a80fbe45b98fdf82dc18b195a68124908e8ad0a0b128b0e45f30ae7836d236dd0d900d97038c038e84a9c254645cbab4283b822db83b941fa916dc3f5a0b50285b14f68aa35120c090715878ac50157e85420a0fa3299563288e60249236d91b6e86ca06cb81b880e220e3a158eaac9117360b97065d2335d583c1005129e8bb6420c816c416bc05a6560f0ca65566aaa3c19ae32ea194ca8b714df232e91736a78a0dfca8b546cb823981b6e124a0e188e1a43640365c1b1e0dbb06db8949824946b05165e2ae50653231181974a9be45cd82398092486da46db236dd0db886c803650365c1b340de6037101c900e500e67071d038381416094f45db2227c2d5605b014700187018ee332a194c8658054b0a2dd11cc0492436d236dd0db886c806cb836681b9e070e0713095190dd81726457902c28136e13920ca48caf4a0c1b248493a329955488658054b0a2dd11cc0492436d236dd0d900d970369036ac555ca61052a321650094c0b9705cd0a338518828d01503a27e8502c28d2146a063580c343eea1ffe07fc07fd01d241dd40f2f07c703eb80fc0a9fa1e970ca647ff832e9537c88e60249236d91b6e86dc43650365c1b3406e203888399c1c3406ec154781f8153ec0b730fe3261045cd9734865323118092286da46db236dd0db886c803650365c1b340d8f06cf81b481bb606f006f3037d80e10070e071301ca80dc40701070b01c440e500e67037f038681c7406ec070702afd0a84141f53082165054782a5d065d2a6f9173608e604a7a1140112e2a57166f0ca6432c033684a8c8b6745cb8b3a8200a2eed194c8cba54df22e6c103408e6022d0253d0832089f020c01398547a05b454700162116748bda45a7a2ffc17f60c73027d028293b1c2c284e54100517768ca64623031e819ae0cba465d82e6c176c8b9f02d702d7c544c88e604a7a1140112e0419059ba162151c06c860802841054f40249d1776a9fb14670a31051a02a0544a38a7051776865246230179823be28b8032422cdd151e2a0744fd0a821187c113a430f032bd0fa20f264265265d0ca50f4745b987a185dda253d53f885e6032422a3c0a440429423088b694e08bbb823a210784fd047041d6e8897502d040145dda32991974a9be42e70253d529604182aed0e5e5272a1b20120c06da09230b9b14e60a78809228db65002a9df8200a24180b629fc608028bbb436d236d90db8a610436401b281b340b2f06c781c041c1c041045798a38017b48ae702ff058885dda11d009248db6436e21b281b340711073381bb052960bda42ff0301827241005194ca9230248a1b691b6c8db7436e21b200d940d9706cd0363c1b3e06d206ed81bc01bcc0df60384038980e300e4b072f01b880dcc0dea0380838580e220e6706d5838680dd80e0e0208232e9197612c503e881fb81e4c0bbb47ff8a6091f1c8b9b13082a5d515f60af3147002cbc50cc8bda43e0216780bf005bc48b786b085dda3ffc528c297503f022dcc0fe2847402e70a52c17b48af605d50b6a8200a2eed188c0b9b13082a598129e8474143322bd8084c0bda44638477c51702cde0802892745dda3118128e294902730a54450cc8af60213010a017b48621027d015314ab48a0a46390332917d628ae5296210a463982d3d19948b1f0ae511df031c0b4f86230114411362cde1ffe0afb05798a19916d4859e023a01738173e05bc44a7a1ac119d60d860329232bd52508a8f149622eed4190a8e002cd02f69116c09b608530fff07a5a30f8185e9bce0a988bbb45d52a38051f02f6a0802892745dda32991ffe090604838104149ca0d8f4364a3659497e0cba436401b281b2e06d4036d01ba80e000e0a0385038dc1c9e0e6606fb81c240924854c447382528128e28e803f8a2dcc0fc0a8f805ed2307813948beb05f70cca84d7907b83292a3ac19348d7e4360233ac0cf00d86145f235d8195e8668189d0652463f093e8657c2ed9228685b0146622cbd46dc19490c50062919350bbb48ef816210be405f13fed28d848ef830782c442eed17b48ae7060d058887d322dcc3e741e5116e63c7e1fce8b731f8d0f8745b98f7e9464831dc18567fda23be28b814612a12909f0231e0fc28b730fe50bbb461587fd917dc13860ca48d6706c302f2d195e8c3b4de70c362e9b0ca6466ba8b28200a37e920f41bfa08028ca65443812450db48db743640365c1b1e070e0713036ac0dfc0e1a071d01041157e8a96066d02d9d16d48b3a421302bcc51308b97176d0fff062301ff01ff40749077503cbc1f1c0fae07a5a1f8113f411c1075ba231d1196844e166d04014493a3ffc120c041046c7a92fc0d902878436d038dc0b60049244a502ed83f641005194ca866436401b681bf40491455fa241819b404104364a1b31497e06ca06cd0389c1c3e5c9208028d8f03870389808208b3a048305b485dda19104ebc285217b50e3e439021c850d900d97036701b681b7c0d9b4a790c6a13c78c9f8200a104149aa9da6150e147a0d148cee19fd0401462302cdd0e188e1b4364036681b1e0718071d8104141d82eda4e3e941f4200aa01d103408e6024921b691b6c8db746dd21b200d940d97036701b480e300e3e072f01b881cce0dab037f038681c74072e055fa9841502889274653219604f008c86054b095194a2804a605cd0a055116e231e188c2cde17768ca6465d22e6c129e96b414060a0285ed431a8220c332a4a9c8644128a1723865329e5c4ffe865813c0232184bc288e74e6727ab53e5a32994fea906c44838365c0e340e3a0398173a93ec09f7917369fba22782eee08208bb648888d8f93f3224182220060c13d822ed91b340e361757040142082363d1b3686c8036701ba81cae9d92194ca74d465d211d01cbca48b09250ca64473812490db48db6436401b281bcc0e5e06f50282c197486360a2904014653212450db48db746dd21b201b2e06ce06c781c381c4c0718072f038e80e5c0410465d22e6c176c8bab432209ec9193e8c6b16750644057b05b48200a1b300dd8041044d984e485dda2f694e868e3e471fa1c810e428b9b036401b281b2e06ce036d038dc0e320dbe06cd812494b14124623201a72177685e613c009d0d18d40b9b13c78966464fc9d78220c0cca4b96839991cce8734436401b281b2e0dbb0395036d84ace2760092509274653219604b3e8cd7066b02afd0dfc8dff46cb81b381b6e071e0249225285db4375c0e409d86157e8dfa437f21b201b2e0e3e4ec50d8f46cda1b200d9c06ea0390a72992ad054c86eb83969394c12454a4c192608028e57439721b200d9c0d8f0395036e808208491448301208324c305c0ca08604472ba1b2039142eed194c8cba53a1a39790e6085e603640365c1c9e636608028ca6465d239791cbe8730436401b281b2e06da072b0365820d824ab4248a92bc324c12490db486dc46dd21b201b3406ce071f01bb00e5c0bbb4853892280ca084e446030bda820c8ae786350306c328c18082c449b8409248db646dba1b281b2e06e2073381bf84e262afe0c341fa20c341f021e4c0fff03f6298410b2809fb020029c190ac2056203de03ebc0fb49c0a0fdc07c2076f09529319c9c000c343e7e165e0b9a03e72253d4a8c858242c7032ec3feca2bb43172270887821e1859787e483292359c1b0c06c609808bcb8318018c9312c32790c9c86324aed0d7e4360233ac0cf006890351056c0557c2b682084249d11ae08e604738252808e809470a0fa10014d7626be452b04b144d9826b742b082b181f4c8c66064f246502d1419491ffe06280315019501fce8c9e46bfa33b81ab606b102d1216850b1817260f6407b107aba6b7820021300130c1ac50f292691131309a604d6009fb076f091f87ddc2bec4d5209fb076f095d80e8826334ca705de032923ffc17bc2438465383d6d0c640c9e46bfa33b80fd48d5b035882d19185c1726089422fa124c86524533829a81f0e87aa46331faf8200a16504c1018ae05dd2450d41720abf4208238dd0e388d97130801b200d940702038301c8020d80491438403858120c084f133582eed2e3c8b16133322c9917d40bda42fc02f2d1ace8ceb06bf046692e142eed17b60bda4a1702b9823405c7a1f7c85960eb50dab06ef81bf8118e84ee44f78abf862729608286835ce124e84a4053f0124909cc86da43640ddb8493219494bea2608131022afd1afc86c042a10984019d60678024921a241ace0d8606bb0239c08e820b9049b22f2d189c8f5b43f523ac912dc0c3b063302958354832be31aa97ca1f768b2f030d07e4830c2625860f15598294829584a9e90471eb50ca6471d01cc022882eda14ac3d6e455e92ce080284820427013e82a64249d4c1025f5055fa98400924849144738252817749143471ba365c0d900dbb12b1a5c2865321b691b6e90af43640365c19b40e5e35c30927437f237fd1b2e06ce06db81c79064c10054bea116b50758365c1b5e0db712e7a12494afe081a107c08f28493a1290129c6292124e8ca6424f245ad41d60dbb48c18365c193e86c806db838ac1c6e049245dd2331816942e7a124ea5d446cb8951912940b970249236d91b7486ca036701ca00e5c81aa1b6e0729072d012494ad0327e08028bbb4653236581b6e0729072d092ad08208492464fa1798198e94e63efe210e0f53092752dba365c1b6e04914258812c8157e98cc176d0927437f038e8157e84b4176d092748a6896891b2e0db710738124509620abf46fda37fd0d9406ce038b01c78173c2eda194c86fe03981b488493a92ad4a5c0d970249225292a34249d1cae8e5a439721b201b2e06ce06c7836ec0e300e3a06dd012490922894a1293172e862728aec45ee1a27487817db8200a2138487431390cd497011ae70927424921444193e8e5743640363c1b761a74093d24fa4ac109274248a1b690d900dbb038703898093c8b3a05d38b6785d382d9d168e2eda08e818f20924a56309231a740473849e8493a949c836483e427241949473625580ca50cba472f21b2101ec12452b2a292e17968d674675835cc189c86662dc90d97037f01cc0b28491f87b5c32990cb05ce6222217720994104215f691fa1b2e0d96353110a709c90ca6437f038e80e600abf48a70bb6836a2826d0d900e3e214f049252930491830606508475823a831e41005124e849e4487223981b64a073082110f043bf0947118f0bbb436d236e90d9006ce071f01cb92544120126b41005124e890649b104014493a329949e68b2f12878104111fe0906024f2252809480bb6455fa33685d5c36e94a0686ce060b81cb83284249d194c84924248a23ac11cc049e4258812c8157e8bb643320b9e85dda1b691b7486c80367038f80e5c0bda460d865086c321b1119d6067806b9835a8346c313a124e987b495d0bbb46c7a366d0d9006ce072b81c842fe619420b3441d21cb424ab460b86508200a249d1cbc8730439921b201b2e06ce036d036580dc004924248a1041090208e6093d0401472ba396d0e5c86c806cd01b381b1e0e3e0376036e80820a0ca420d04928493214e820928c67028c02a1c14348471126d092746c7a36590d900d97036d036f809248491423a0120424f422384ebc9200329431fc0c7c90e208941182120c10420924914344a5116b85dda1c801cb40bda4328217c864fc1b2071f4172815ae0bba471ba1c710d9006ca0384038589d9425c845f4100515ae08eb05872213c20842eed1bae0720072d09228214e0bda46450650829022a6c51f41b2036d42eed419490a705f706518433825c8246414a051d445145db42a6c153c815a48708ca74553092746532915d14d60536053703c6c0f7c07ca07cb03e6c157e8dfa437f21b201b2e06f6071f0375c45668bbb4296014a414ac245e077da1ed11eac8bda4ae7a26c80904291e0a580529052b03bed0f688f564ab515cf83a201f4921b4100119d486764677a33cd34188ceb0677019e00cf4083f06bf0352c0d8806b6111a0bcb861588d34468c8d7e0ca48cea4677a8bdd19d6067805f9030ec1afc06c444b522a1454d06c4195f0fda02002194945e20670061588d8947b08d8646c3a1b111b148ceb0677019e019e40cfb034801a581a9c0d5a06b9835e81afc0d5e06778355c1ad40d2b0627247d4311610f0120302f2d45428bde02f7014a40b04864c441f88bec0ccc040c513a22098348e1faa080084014329232990bbc23d705f982fc80c3c0582432721931159604140294819780c688b3e02062262c45ea083a020f08dd90b58088b044b224f81d649f6b089d011992b5886d446d5a32c81966065803640365c22b88d8f06eb87df0082091b91ded23d647350a56456123bb4200219492214061e115d831391ae68ceb0359035b80d8c06190657a31ec1516066a51e08160917f484143db9092647ff817f015d41f7e425705d1832928860457622f70627235cd0d748d764675833b80cf0069406b7034b80d8009cb11d121001107e0bf60206219390824082702a809d78200219490b0484140206220f817f48c7b271523970627260f46b9c1fa9185e040045e5a359d0d688d6a435b233ac19dc0678033d01a581a9c0d5a0347035781a2c0d2a0679847d421e0237342bf020fc0818841204130209c46ec8652432f019805a347f9128300550445b04004329216091596041402b3010311074083b020f01864195e8666033402d681d64913a462122eb11a688d183f54194946ae22bb062722c1d0d748d7645fb22c1832922fcc17e40c3b0583a32bd0d52865e067901b04326436190d888ceb033c035381ae60d6a2f1f0652519d82c1d1a9c86a9515da33ac19e40d67036088bfc5e5c10014668857605f988aec45ee177e0b09040045e5a359d0d688d6a435b233ac19dc0678033d033fc1a9c0d7306bf01a381a2c0cf302c225f04189c8acb02b3015a00818883a0423810884604913a118a07f910a588c420ca48ca70d9e214a513f424990ca49fe44657a155015360529052b0332c0cd0095f049b224f83ed656b2346a8554045f8eb2861d82fc8195e8c5f0c9905a90b3909264250824fc5a3433a945aa33be0c30056602c128a1115dc167843e422b41168819c045cc861605ef017b80b08a27045770bcb46b3a35a919d6067806b9835e81afc06c40627218640ca48caf4ff22199814ac06340c990ceb033c035cc0d888ad60ca485de1164a30ec17e60b0746a7233aca7e4194945760b0745fb019c0189c86ba46bb233b80cf00d7b0360019313efe88d61a9c86a84675819e01b0c0d760b818c4e914f819c0455c85de030c84b39040c1949454222a64653830bc17969fe40d918d678329232bd36788ceb06b39bf086c32492036242aa80aa0052c052b0295d14c4419d230a124608008652513fa105017bc222c46a72353d0d508ceb0677019e01ace0d860352035d817968ad64627218610e6c194917e60c3b02c125d20657c89c5125c194944e80bcb435a235a919dc0678035f01b100c84896a0c2c05ee0a19864c8617a2678329235390d528ceb0679036180d820caf4333064c8329289640b048d4e4354a33ac19e40d6706c301b0417968bf2061d848883264100117e60bcb46b3a35a919d60678034b03538440a8d2a02090209c2fc488b6080086524627235cd0d748d764675833b80cf00d4a06b3836181af606a80360088b10b048402111a02f2d17ec064c432f06348329217780c2c05ee02bc232bd0c7c19321396275e08008a56052b8881519d60cea06b3836180818883f02c128868189c86ba467701a9017bc061a15ad06524d02a30ec9c54100517768492436d236d91b6e86c803650365c1b1e0e3e06cf037c80dfc041045ed22afd2398107208008652467b0351c1ae60d7a06bf010d1189c883f02c122f7815ac8618031a019310ccc0bf210990caf8329219c04366855410ed210c021e09a270677a33cd189c8678033d030bc0c3206c4035b21ce82c225e30583c10010b08a1bd441585cdc6b3c1949438e1a27062721868185e061910e62353919d60d6706c302f2d187632be0b088b07456b22fcc2352351e111c0460467fa1a0519d6067806b381aa10dec29e8098c6c7e080085844583a423010560bcb423022fcc1a0c9420189d213b4218086b519d606890ad821a986a7035cc3678108c4103065246b3886680b0886a84354a19e019e40d760360831390c9c8c9e433302fc8ed7c100117bc082b05e5a11810d028d06433c019e80d5006bc0583a2fcc62741001124c865244b90219c42861a2706272858842de8ceb0675034fc1ace0d860bcea10310928217245ef04f1c17968b07461d81aa1195e8a8e3543040048e3a10808ed41001124c8cff068583538429a88bf423022479160e895b0211024fc87e485600b088b0745ef02fcc278e214a4c1d833ac1a8e2b5a1a9c86a84354a33ac0cf00cf2067505e750d020d0f0c2c0460867f81a8428be118208008cea06b3810311796847c05ef11da89fd816111a9c86a84675819e02f3a8681216306524d170689c193c8c4e432f017b8ff2414b00a521df20d88867806b5116d8200a2eed194c8c46020826a9d109c084a0613827c909cc8a7f065d219b108c410050f1006700836010410f3c890642330c46423121100f49210f176d092745dda31180ba809670dac01398d9dc64ecc75c172859bc14a4327427d913e6884b08b50bbb45ed213308e54100517768b4e42d3217d841fc094f420c82c6c2b943299198e0a7b18ed0bcb461d8c4e842704108493a839c093c8dbb437021b200d9c0e37039902ee90bb8a0bf194d090617570927472ba83848b6426c85ed410051b2c0db70248a124911fe426a124e8e5a43972365c0d9c0e3a06dd01771096412460802916b46cb836bc1b6e0dd703900124911e4841a41950c9f4328217c831e41860657c429c4e5441f02494249d128e04a6024922ee9228a36de194c865805cd96e385cb02d2819748cd6193f1a98092304b0093d092744a39f9c86532814c229e8202124e8ca6436a21b590d900d9a06dd839781bfc1b48093d06c8036a1a988abd8bb78493a5ae5092284a40d4c232990dac915c46cd019908c44363c1b76404e08028bbb436a236ad0d900d9706c7838f81bae04e444e52263c131c0bda44d9841085bb816e0783431fced7c2ca83f2418681f3e07e807e7068680c320c2f0ff20c4e8d7e02afd2fa88dfe445903668fcfc13980de00e4b36770e374826a004838ca81c90d941b260e308719436401b280da806de353d0bba4c3e05dc831e0c9f86cb8375cba643bfd16fe1e0a1f4c8b7f0f9d2058064f219390c64469a40aa3efa18fc08f6064da24690a12147a375c8c0f06058bcb8f6d0ebe8df782dfc7efc39790e60873243640365c0d9c06d406cb01b80d4f4319864dc24990ca48aaf5020832bd0a88054602821b4a831806a49193685180a0906ea2e9906194065040145dda2b1c0ac80f9e47d3a2dfcb70c2278089c15063ff680be0cf00d16245f0fff03c0a3b780e8820174675833a80d121fb8491781b010d848678033d035d80d10201c48fa87fd4fd8410012820848e4d87211b8b7dc3ffc1a1606a106b9835f8193c86320ff2031390c340b2e4950a29c826aa122c08fa848bc36702abe0d94399e1c6e8e3b4364036681b7606d6353d0ad702e50590871b8bba83552355919d6067803601fb882a01b5f832927f910c640c9e46bf21b0119d606780344836180d44122f0657a19a4dcec36ac3568844e08cd06524fed032bd1b0c86c44675819e01afc0d6a0d1b064e8329230ec0ccc0bcb4fbe864e834c834e80d440926491782abd150c0a8a0282024d911b4286a131e2f6a3f5a0fff0a0c07f043f708ceb0355035ccfd8419491afc86c04675819e00d120d860351048bceb7419491ace0d8638d90fff0360219e01aac0d760a330c4e864f26aa450d419491ffe0632064f235f90d808ceb033c036181aac0d760657a4281185c2cba0dac232e1ace11a63f21094a0d3e84668360219e01a3e06a23ef5040144e5213910830409217768c463f070bbb46230359c1adc0bcb4871017e015d40bfa44cd0138509c88be705ed2307d1c7c86c81c8d0a560c9d17110ca511921acf0b7e02e096b68493219491ffe05340495824bc12e6621e124c865245350504849323ffc0ba4895604af0aaf8200a2eed0988564e124c84a925cf04004329274093e088e7e03b503ebc101c0bc60fa0a1548155609720917a1a250d148d16468ba33ac19dc0678033d035f80d240d3606c5832790c9c9f45463f032bd0c600a5e1eaf1c5a44d5a1410365c55623e7e0a5b1ed51f110f98832791afc86c04675819e00d2206a2026e0135114bc0a860dce8f57826e1f2a8d97a36a9231886ca05cd01138d68c29781eae86300f8c22a183e40064e4360219e00d446e760ca48c7e028e032bd1b0c8ceb068581a84e964194909a89d2a03492193919dc0c7e2497065244fd013f809a89d2a034922978193c864e467703d5d18fc0d8727671e6d064f235f91afe86c04361233ac19dc0678033d033a80cfc0689034881a640d640d6706c301b181a340d2e069d01a880d1012c50f6707b583db405040f72871b4f71c27e809fc745208009edb0e8c274513556846e0a89220f820647890f19c1001124c88ce0467891a82a907b453a920ecb452d07648282048bd0a187872080089264f3887a610bf40bf7026907acc3d8885523a5f0400449327ae808189ea24413024690a3408f609da0aaf8329273793d6a0caf42a21b9d8824a28b8d57c2aac0a9c055103a201001124c8652420627a89104c091a447b024d938c09ea303300caf8f4f066a849325041091c846c2763040047ff82098123488f6047d85d185e5a7a4d13f404fe05559d2a82002194909b81e800917874a9133e146d45430544910bc0aaf4413024690c2c04e9047b032bd115c49fa08008926432922218110e080a0e6f2135124fc0a860aafa32bd2092853a048b050e820022499119c046839db040044932194913f61daa4f2022338119e04680775879340ec88a5a0765a13383ca6091a454f0795919d60d7e0327231f8d18434ec3b5e8c7e0a3d0d0b4344233ac0cf41daf43611b5e8329218c03a140a1742a9024691a1686884675819e81ace0d8603611c6c8efe04b1408009e1a0f0e078903c66922f468b2617d0cf0083e021897128200278b9107c08460be504de8f15233ac1a4c188f20970400467501a44081889ab42189523820022fdc26aa099e0327210310d82843130650e7a452d073c8200218c00c641cf60825a20f808621e1049aa81d1020641001124c865245e5a1ad11ad486b64677019e00cf406920362033cc13568caf420625060151608860443927984cd81338258a1df6431807428ea3c1001124c9ddd454f0154812de04b60ef3a33ac1a4c104b4218843f1088408873bbd0699069d876bd140e0c7e0327214790d82848a3065069613af04004493219493b8e88060495077280c9c851c063f028d83b5e8ceb068581a8412348aaf4a0e032fcd0e435f919d60d6723d704004edf019391afc86c14675833c819d40d273b59040043292147018fc0a360ed7a33ac1a1606a1024722abd08620cbf020625ce0657c19491ace0d863791040c4218904b8ebf873783a309cec0ed2229783d8c7671245e86894675835f80c9c8bf7063f1bcf82002764517ee051c0ec9248dc133e15234a36a209848d417b8e91419490c9c8d7e4360233ac0cf00689034c834ec1b0c06a205038760d0a88488a124c8aaf428f223d89da419490c6006320962874283a8e1d640eb622fdc0c9c8d7e43602745119d6067806c301a88195e8a8b373b040045e5a1ad119dc069204d3a26a9107c52da08008a9e02a9075243aa48ceb06bf0193917ee0bcb435a235a919dc06780349034581354880a245f0400449321a240d22122f44430221c10141414134d04004e9989268200224990ca49c750657a151018fc064e46bf235fd0d808ceb0677019e00d120d2e0351029c8155e9d314467011a050bc1001124c922f42210221c4ebc2abd0a14246a08008d7e4361233ac0cf4069103440743026a4100117ee051c05e5a359d0d688ceb06770342c0d24745a14b60a5e0f5304d4441f048e8200235f90d848ceb033d01a440d1009a6441f02118247419490d388d3a4675833b81ace0d8606bf9c6c82002249939d68816023403bac39dc1cec452d83b2d37381c752147065246932349d19d60cf206b3836180d8271b2355e73b235560a5e0ec90400449327161081204420443039fc1d2c08060405024b838da9cdd052f073c8e34871a838ea1c944d57a18c00a740c9e46bf235fd0d8086c14361233ac19dc06780679019e81a760d4a06b3834e80d4806810351035d819f406a903440143911ae08df0745a72b50a9c1cb843201bf0851fa23ec0912061605e5a31280c30062609ee22b580b082bba0c2c0bcb432007258155e8a2f02472186015ac0e8642e5072750c480bf3045f016084354313927b88594057f01d05294085a815dd0a9e02440a3f832923ffc195e8c7e02a2019391afc8d7f4360233ac19dc0678069d81ac81ace06c6069d01a88147e88fb0e3e2154809101c790a1d1b9d462503ffce3b418c817968c3b02e8866a86c321b1119d6067806bf035a8193c9b720c9d0a5b1cf51bae195f11111b7704fe1377065246932349d19d60cf206c301b04193c9bda0c9d1bd208010c9e4327256b4195e8c7b23d70f6a452d0f5783292137014b60a5e0de9a3f68388207a947ab8281d0d328d36469ba33ac0cf00cf206bf01b101ad60c9e43272190018fc6f22124c9be70917870c1141e0a0e053983279126c8d7e4361233ac0cf4069903440141111ec246a38469c2b463f0151037b2193a1ed40504434ca34dd19d60cf206bf035acdd74194938320504434ca34d919d6067806bf01b102766327a08008926432926fb519d60d3b06b383618195e8630064f235fd0d8086c14361233b80cf00cf2033d034e80d440cfa035481a200a1c88da0237024d9150e08f60824a28fd091c89fe032006fc10ac205620407021a90c4c160a0c2c2f2e16f405be0fbd0d0b06bf032790c9c8509028c891a832921a251a2c8d174675819e00cf40d7e069b0362c193c864e4282218c0d6641b010cf006a204fd8aaf8c4ca2e9ca1d427ecde3c11b0128c8412123d0652468b2345d0cf0067a06b50362c23d42f2e124c8652496286e65194e1b9c07b501ea537548ceb03448359c245e1bae46bfa1b0119dc0678069d01a8814e40a174557a23680a8c24da193c864e4319031ec5e5c19490d420d7e064f219390c640ccf063d82f2d1ad48678068b048bc14e42abe0a880c7e08421ad0832926e4d19d60d860657a6abc7adc19491a16069c0350835e81afc0c9e432721978124c86524657a361d0d888d8b4677019e00cf4069e069b035a81a2e122f0db0024d936e807a94db1229cc11b41011155f146945431b708319019005e5c249936c009364db12190036c80aaf451b8246911b608da02f706348daa03d5c8f5c6c2514e61ea630c43dba1736332a18fc193a351e122f292b0dfa482684490200c32990dfc07300d748abf849322a6814e61ad0449b233ac11ec0d0b06bf053e048d4285d11b424da19748a97157f116c1bf506524344a345d19d6067a06b9835f81b1612a5189d1ae80ca509f644f921804310c249928c8048e425609368493a460c093c854a08bb98ce8d9384018917a24580d129a93142f0652469783618d444232d08cc88b22ac10d864a088c4e85f3817f85ed4557c787c2eed157e949e06fd21bf90d900d9706f3038f81bae04e148e50272909ac0bda4505817c8513c24991afc9410467582368c11c1949195e8d8646c3a33ac19dc06a1035002a38557c2eed1bae07202ae108b20821054a045982afd3194232e0ca48689468ba33ac0cf40d7e06c5832790c9c8c5f35d70aaf43272333c547418f8657c33b8343429fc65d435f80cbc327a0802843c021c041085451a868398059348a1c24990a841a860d3d89368493a363d1b2c86c806cb837e82286894e157f0c9e43272199891141b884a7c19491a760d86051da31f8657c249d194c894e02a005b345db4273c2a0c235c11ce0789452b1aac8200a329916fc1899020822398092498a4436d242bd173606c805d317138493a36ac1b7c5bbe157e853e197506300d4926aa464f43198193c8a1b46bfa33b869d41005109c084a13ef0652464f21b010cf0066103510aaf8200a249d119684664459022ccb5841005119684664425020bc208433ac34e429580c60053a0a19065243452345d19dc067a034c0362c195e8c3e22070652422b013d11a5e86984675833b81ae60d8728cb06d64ab60bba832921a251a2e8ceb033d035cc1b165196080284914249223fc820c249d194c84b1054b812450db48db743640365c1cbc0e3a065d22e585db424990ca486190657a36191b168ceb033d01a581a2e09364224029d84ebc24991ae686ba4675833b80d120d2e049b2112080741b680dd40dfa048fa13850a202afe0b44864c456791a68d1d0313921401a3546bf233ac1ace0d8621d70c6605390a1a86bb268690cf0063e2d750bf2179706524327232790ccc0bf20ad6817b8d0e410011afc86c04360a33ac0cf00cf23251040046b9a35d90d788ceb033c019e819d40689035403418c92432bd22282f2e0ca48d7346bb233ac0cf00d86036004694657c35cd1aec8ceb033c033a80d5067de19d48cf34675819e81a9c06b602c122f785e5c20e8208463a40c9c8c9e463f818c417968d67435b233ac0cf40d4e0679843c0be0c67d013f6679e194c8e73079b864211974949e072f21cc10d900d97036d0393c1bce63ce080086524ce9218a00c520e9a077783aed1f8c8fef4326216581afc86c14675833c819d406a90206243c015d62c1e194c991f065d252781cbc8e5f439821b200d940d97036d01ba81c9e0dee072b0379c31e60a0a0ca484b1433780744332f0400449322338119e0468040581d911d3c8772476d21dc11d968a560633016580c8218eb46bf235fd0d8086c14675833b80cf00cf20348834ec1ace0d3a06bb01aa4147c8a1b462725f61137405fa09a909264329265cc1efc0eaf47ad23ef90fbc8f6b452b0319831d68d7e46bfa1b0119d60cee033c01a241b0c0d3a03520356c0d4409364ad8011c414e60aaf428721510195e8b8f05a322f7c0c3015aa0800892647ff8653c1d540ea74759a1d690ea88a5606330190431d68d7e46bfa33ac19dc0cea0344834ec0d5c06b2069d01031126c847e0575811c414e60b5a4287226280ba48544051fa2668270c1658328807ae47af21ea531d263ae1776848005252291d180c323e14ac193307efa64ec31d6064e47b7a31e80900292a1afc86c14675833c819d40d670354843c0bec4100118cc0c9e46bf21b010d8298e90675819e019e40f8a067501a240d0206a90206243c02b600b07421108bf85dda32990c580c5b074d81de00ffc07f847e3a1fd10ebc85960c74863ac1eee8480052521bd90d9006da048fa23a831da3d9a080089264260026180ec00f1703c4a1e5114ac0c66064f235f91afe8ceb067701a241a74093642388a1b86bf24798360423a8123e84800505840313112145214ac0c66193d05290320864e86bf21b0519d60cf206750359c0d5210f02ed504014465a1b510d900d8f06e38104111fe25aa0c7845021d5e85b80eb50b732eb3092748b5a365c1b6e04914259012c40bb88abf438f21b386ffc37f91b341b5a0c8216b21776858a4c5a017c45ed43ffc0b048d4e4354233ac0cf00684035701ac81aec10a002e902d5d16ac864111fd0bbb458722ff82c541f7916dc3efa26aa47ca124e8d8f46cb21b201b2e06da071b836f80924981f1775049248c291438200a2e180924849142ee220d8121c85b0161d05962efb092746532365928748d9705d3036f80e6011434b26849e8b6e04008433010b82dbc04004433182a84cb863a830511b384932194914ce0670155f08fb0320812392aea193a08008857042f840c885396cc836d236dd1b7486c806cb81b381c7c0e5e071d01cb8bfc41001124c8cea034485d68206438290e0c8e0e43640365c1b340e3e072f038e81cb65fe211ec0a87147505960f9d0689468b233ac0cf00d2606b505fb026f41001124c90b1049f8103108f8245e08c084482ef706ce039090a783752375d0dd886c806cb836681cbc0e3a08a1a396cc0f433fd0d048ceb0679036181a8c1703155f0ceb061791c08200260cc08c0888f0206233cd0cf406b622db116f19ff119709bd0bbb46cda60750d9c0c1b060b81c845ed410b820641078206410010818886a4675233ac67b41a2449b419490c520c561477094a093d16cc0bb90d8f46cb250e90d900d97072b81cc02d98450e0800847c047b0103121f88cea44b797fc84cf840c820021ad11ad686b64677033c80cf4069e069b833cc08188a07023e0a3a847d011f03dc4359d2fd68ceb046d957184550112049b42eed0b840bba42ee25b31182e0c1b17b505961f77048e448f223dcb7b430bc5e5c3038b90424991ace8d6a4675819e01a160d162f9b067a035b0bcb83292359d1ad48ceb033c035cc0d8851960ad0161211bc05682df3176602c222c1d17bc5d9e157e8dfa46ff21b201b3416b4036b0466849b248bc11ee123a1a4e96f7091d09ff0f43040047ff8223c1056082a02e48b46820021611160e976a42b402bac843c1001124c89720bcea33ac19fe0d070685835381ae6119f423021611160e842204158103121f88cf344ab819e80918848e435b011c91554176a05678313917e64406124c8cea03448359c1b0c09364b8185e290d028d06433c019e80d5006bc02c222c1d189c8bde05f98bcb820022499233e846044550255c0818882b04150161123aa123211f410320ad010320e700ebe2e8f08bf4230242cc1156088e21f90926432924420126c90b3467fa341919d6067a030c836180d7844660b088b07456782ba85e5c18200c0c2f2e08008d67435b233ac0cf40cff0679822fd08c088ab239b08aa126d0770074583d1d23663ace10ce0432042d81d440eac0e9e039b0517875342c58593c100517768987026204e189678d4e88d9a18200c0c0bcb46b3a35a90d6c8ceb033c019e819fe0d16067990e0865d22e6cb97443e8362433ac19fe118228221a26129e88972e470cba45ed21cc11b2e1c8217562eda194c8d8f46cb21b201b2e0e660398149685cb82eb8167416ca188c094f42280b3783048bcb823d048e8ad887e4830d078086cb873086532450d17748d97071ba45010d900636072f0cba8677840c869783618206c32be0db006f602430a478493a3299093c896702ea01191197485cc114f0652466f10e3867586c6827221b20375419490da806ea2de7047a081908db123d058448ea891e86790d0f847d0237887e413584f94232d09c884542d7b066c1757049e445988cb8545818f80c9c8d7e4360233ac0cf00689035113b589c5065285d58bb782270591883a22c391b2e1c1a26aa51b62c74232e0862085a0a36a4d54206432991b7686e0436401b381bf40e37039902afd0bb8853e05d30cba8653219450ca08cc6066b0cba84a3093686532232d12d486d642ea0366819748dfe029f0abf84cd040d89c5419e00d80193a0924918520e90fd707b7219c0b5741005124e8d8f06dd81041112e127a0a5c0fde07c316a58200a1b241bd40410420c020bc5134594d0904169607ed83d6d140c04d80233259851b56845806cb859c51b6e08e7123f0fdb0200a249d2d0c855e0806a39790d9006d4036d0232d123e884b022c0251c2ce23d6e124e8f5b4503013602cc284580b38a251c094c094b048fa1b691b6e86c806cb81c600dfc0e3a055fa2edd0a922eae124e8bbb424f236ed0dbc86c8036501b680dd40dee048fa138509c88a1f0811a17f8525c2eed119686d446d5a1b201b2e0d9f07030375c085284e445ff0af78639030d866543eed0c14164c1eb70abf42a48cba83188bcb85cd8cba85030573d1b2e0da706d5836f80dfc0e2e071d039280e6007340465a11991fb6100d0b1a83d19124e88b305478127914f62afe13be105d079301fb80fa207c203f5230bc258a09274329232991ffe15f643170317c28301609065d2332c0a920caf455fa361d0d888a7b0677019e0093c8d0a06af035981ade0d6a02540174817968ede07eb231fc15d40bfa45ad2134447f41005124e8bbb4623014f8157e8548024f21138112e04a60208233291b1e861c4364013240be206ea139515f2429f02afd0a9022de080289274653232e90a920abf453d812790900096707eb22edd173c889a02082363d0d9286c8036501b681bdc091f450f0291d1494899a063d019311afc8ceb06b3835b8179690e205750bfa8200a2eed188c0d9606db8375c1bd60e4702082132011d409ca48e501385123e8c1f4290817c85154249d194c8b8a05c581f581ee48f5f42ed214b8228a411e170c05c10fbd0b2b1d650926425c025b849b41978329456a81fb65662124e8ca645c5017180e90077403eb03c1d0fcc8f7247f523d7d0b208a5a05bf010f81c2e8d97208f0e8a07ef158682981139836d21b2037b4100517768987076303c591e568f2e03bd22818087c053005bf04100270c1f481dbe0fd643c0a1f9116fc0a06021f0329927b0956802e60cba88578491820024ef827b418c42d1447285ed41b090cf41a22172e127a0e402f6a1a16247a139491ca060f0bda88448d7e86cd0e3b85cd118c826c01324270c10051cbc873043640365c0da80d96023322268208454a512e4152e03a2155885dd2444865d430685ed448bd0d128d16468ba33ac0cf0067a06a701aa81ae60d7e06b50362c0c9c8c9e42f7010010ca48611032f032bd18f610a045e5a15840ac40b0607ff946683640e5e837b237b91bde86c803650365c0de80e5f08a1a28ad201a0b9702ad116b82002130409840e73020313ad82002548d100e040602f082f1ca50c545c080089264329218442a2488860443820181014145c09ce14a1820021010101c05e005e314868200248dc091c891e4a7da11b028b814c7430f04d5408188846042384f7118f61501467594fd8329235f8193c865e28c9065246c3138a8a72230bc09d253de0a14327a124c86524a468537919d6068906978359c0d8c093645e5a43881514095704ad0186413dc8caf45fb866a8a6c0523429bc8ceb0a5ea1858a63419490d420d7e0557a32791516488a0800865243308531919d60d7a06bf032790a1405ee031a2506011bc14c749aa84e6908401032296c51b6124c8652434483618297a89364657a177812ae49fa124c868906978359c126c90e2054512c4820021949080c080e0308810011796923706b3a1ad1091c8ceb06770211811f4047c0210035f80d3006be081b13c88793148685bf82b5ca16c1bd11bd486c80365036ec1cbc0dfb085c93af86650cba832925234195e8a8b061f02abd13d492700d43092646c32362d19d6067a03508345ca3441001124c86524a3721024110c0887074b024a817969237093f0359d1ad4891e4675819e01a0e0d7e036203279195e8c5f0318047283e8810010ca4840c430891f2853b0aaf849b22a28557c1868597442809c54342c1af4091e446d8236831a42758557c1001221410320bbc0bbe05df817800bc2140a0910847c8091c891e4a24250f50bdc0c9e46bf21b0119d6067806c301a8890dc1001124c840c44430221c24fc05ee0329232791afc8ceb283304004405011e8a0f4363d1b2c86c806cb838dc0e6042a6259e32be0ca48caf43212361d19dc1afa18341626284e10b908a1a365c1c3c071228430dbb46df21b201b2e0710070f02cec2d3419e835e43ffc3f642499249424da1a0e0d7e093d8c9e86c310e78329230f821c49114195f0d2f06b38438827b433ac6b9c35f90d848ceb033d01a240d104ffa08008926420502338119e0499077583bbc99dc33ac0d1248be245812360917891e86bf233ac98e41001082c082b048f24660230424990ca491da48e3a161112ae0d4e435421aa519d606780679034fc0d0206a206bb01b0408c08c4e43272199813ac0aaf429a028dc13ce2a3a0c9c8bfa46bf233ac6b74100522868d9706cb0104111340466436a21b590d900d9a072f038ec8a0c365c3894287c525c365820841908327410010aec084705e5a12391ace8ceb1a1708de02370634821089ea833f034bc1ace0bcb4871013d913d484d1115d122f155f0a76126d0630195f0b160b2108f6126d0d971b2d100d157f0f26274b0a9e025b048bd0d148cee067f01a60115c40de08008926496284e25110c0887073ba3a682502861e09c8819490c9c8c9e45fb831ec13d6869846770361c911419491afc8ceb06978361809ec8a8b030c8caf8200224990ca48fff09a3a216c269c12c349aa847d5119c08cf0234812581d8e9237030f02469153c136146bf21b0119d60678033f034bc0d5c06b206c301b181aec0c4e445702bf813dc8bf702d6018640ba2066a195f064e464f22fdc18f60652432f032bd1b0e8cee067f01a60115c27ba0ca48cea4677a33ac0cf00d7e036212258329218a01dde0c9e48faa35f919d633aa0ca4933109a004b0d0c500eef099d0c9e8200224990bc413344467048dc48dc35f90d848ceb033d01a240d104cca245812360917848e820022499119e12ff0961a177826388ceb06858351c1a9c0d7e03272327917ec122c0583248bc123c8416059f8ad68329233a80d120d860363048bc25cc1236048f24895124c865246bfa1b010d828cee033c033c80d4806a20354848f4126c84ac04ad02abd0cc20caf463d866a8200219490c500bbf02f1032791afc8d7f4360a1b0919d60cee0679019e819d4068906a501a900d520688091782479247a1242216b04ac155f0400449322fcc17e4064e46bfa1b050d848cee0679019e80d4806a9034402c19123c8416091e8103108f424da17e4193a195e8d7e46758d868329235cd1aec8ceb033c036180d800caf463d864e8308865284ab84f68940839dc1d8e12a142f7032791afc86c14361233ac19e4067a067501a241a9406a90344047d4245e048e448f21001124c8bde05832211c0af0840c447b811b049b419390ccc32be195e867a1b17040044932194917968d6746b521ad919d60678033d0342c0d420d4706a7035e81afc0d16067983279245e11f5024722479247a09364256011e8155e840c465f8142811bc18d22494123708f9127c8545830f893cc1d10937c18c40c6411ca09ec8d2f434c233ac19dc0d7e035a11ec8227049e831f066a86758d2f876f01001124c922f08fa81239123c925a4675835281ace0d8605e5a496d0d8086c1433c033c80d4406a9248905ee193d0400432921a841af40d7e090b232791514047a0557a10310a140cbf046f030bc31a4361c657c1a251a2c8ceb033c035f81ad447b224360936447b811e80818841602bc0b068200211b011b6040c456b0211c583448850ca48d0b4344233ac0cf40d86036112258493225bc096c24da0ca48689468ba33ac0cf40d7e06c581939193c8c7b032f0caf8685a46a50d10867a02f701b0864f424990ca484a00557a2a2c873c10011a1606a106a3835381afc064e464f2481d0cf006a606b502f2d0be011e1160d04004493219491a2c06c4049b225bc123c84a002360236c155e840c45458211c195e8b06462f0ad682002216c0864103219d48cf34675819e81afc06b6064f217b85e5c3178657c2abd1a1c86780d450ceb033c0359c1b0c0d762205084702d5057885dda2fa88e8c100110ac085e0819097202cb0219c091c85844687a33c8354c2f2d0c62327a0bec332a0820884e13e504ec09cd088e0819099704cb054185dda272917fe13860b2c086708cfa46582c2427e813fc3a9a0b2c46ce1ace2f2e09cc27ce177685700265016490be2272a14ac0529077ba1df1099004d609c310c9086b8438119fe8d064675819e81ace0d86035e110285e5a33ac6b3c2a2c657c31fc5e5c317c64f425c810ce119f48cc091e858b059184b90219c0b2c22fe0ef886411e0d0f6e43208fd688ca8d0e86790d278354219e0340c463c6bfc1658759433ac6bf435f919d634ee19dc356e180c271e186e332a0dac915c46cd017301c762eea1b2e0dbe093d0d971b6f042411970ca646dda1b810d9006ce06fd038dc0e640abf45dd217710b98453a124e84b408a6a2afd0b980dff45dd21b3838f433ac1ace0c2e17971088093d09274653236f80dfc0e3a03980450d093c85dc425a01750157e866419750d97037f0abf8493a32990da886d64364036681b760e5e071d81279197485d40bb90d971b570a9619750cda1975092746532175009680cba455fa39790d9037ea1b2e38ea0ba832ea1c74073008068bba85dda1c801cb40bda464fa17f8328c16643f24100517768987073b03b181e360f2e03bd22818087c10744270a365c6ebc1001124c840c449b2108812dc22fe150c05280a3d086e043b04108200224990884088608bd04004230222fd08820f26223110a0195f07ee0884044281dbc43821ad486780d890e5e43640e378200a38dd213286c8021c010f0876419490c22435e0ca4861121930bbb42f8817d0328c2a2c4f544280875c2f2d0af0909e0d690481054b896a820024014493419e0677c33fd1a0c8ceb033d0359c1b0c06bc085001fb8877410010858422a1e4c43ae0d941c721b1e10420ca490e64309043890c2c32be0ca48c4e43088337c657c19490c2442ea080089264866810311156042c045fa42cc097024da0ca48cea4677a33cd19d60678033d035cc0d8806b6217f09264218042c4216624da0ca48689468b2345d19d60678033d035cc1ad40d8b0850032bd19be06160627218785e5c249d12ee097b093d088e08c109264852065284b70115845fc12e0088c11820db48db743640365c1cbc0e3a080685dc86370bda85dda18380c182f6a0cac24da124c8652424c8caf866f030f8627433b86a5c1245092489060475841085dda38dd1c7486c806cb8363c1c7c0db706eb82f690924860c084104e48218015a42c2410c0206433ac35741b206ddc10310d6c867a19e70ceb06bf064e8200a2eed13660bff0208210684e5425285dd4306827241b201b2e0d8f06db81041120c12460e60100d20cf040146db8375c20d88492420d04e18200a36581b6e04104241049186d5836f81c7404664465a249d0bb88bba44b38129824f4249d14f404c6081a2365c1b7c06ee06ef81bf80e6009ce0806813b9157e889b02a4049e83640d8f85f384e1852b8305826f414e8149e2abe08028d9606db8124509248482047504108493a1ba90dd886c806cd036ec0db8049e4240049184fd04f48545830f84f74100517768d9606eb8379c1bd607200270a272917fe0bda42f9028ad144e88ea0505a136020841005124e8bbb42640132417b48e3e439021c850d900d97036701b501b7c0d9b0465a127908b01042150c0a9b02820a1784fd89d788008ca68200a36581bce0deb02082282c11d4289a081889364677a19e068b419c819ce32ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18592 22687 == neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18592 22687 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [45, 65, 78, 90, 99, 109, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b45 b49 b54 b56 b60 b84 b96 b103
