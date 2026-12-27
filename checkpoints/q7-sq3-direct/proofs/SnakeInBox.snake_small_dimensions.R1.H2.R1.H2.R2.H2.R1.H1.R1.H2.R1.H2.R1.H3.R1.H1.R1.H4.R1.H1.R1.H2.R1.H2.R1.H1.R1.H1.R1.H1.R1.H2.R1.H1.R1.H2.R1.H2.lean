import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341569134595) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 118482109776551452888604806) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))) (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 1187857)) (.fork (leaf 18143082831885) (.fork (leaf 18143082831881) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10671579283) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130304812884139)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416605713) (leaf 35737416572945)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 132504104607919)) (.fork (leaf 132504104607917) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702322573461) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 137221566956385805480247430)))))) (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 48933166964805)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 58829174317131) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 44535388872717)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 43435743043599) (leaf 61029271330891)))) (.fork (.fork (leaf 52232104534031) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131406606508239)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631447)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 123710025179297)))))) (.fork (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181492323) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773255855) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (leaf 132507057856721) (.fork (leaf 141303419347153) (leaf 149916247450678124873580752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 70926621139033) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 136905775456473) (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607277))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007)))))) (.fork (.fork (.fork (.fork (leaf 70927023824991) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4358445) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4260159) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4227457) (.fork (leaf 4292993) (leaf 4325761))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4538831) (.fork (leaf 4489681) (leaf 4407763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4473317)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 12214558774))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38924746820) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 5702213)) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x58c02c6383ff8b1b458c0072781d240ee80f8603f158d387ff03ffc1ebe8f676c5fb630d099d6052141c8ffe07ff9631c0fe007ec03f4af8d09f3c851505170267eaff43ffcb17e84d1078db62fd0c8404ceb13d12c7b0290a0e6c57162ed133f6052141c8fff03ad03abc1d3c0752072d8385c0eb80759475381908133f5612141c8fff04738267cb13eb1fa432103f3c0fd40e4603a201dc01ebe07c003ef550baaab223d9184c8ffe2c38961cd15dc0aef02bc815e81c7e072103a103a1c1db60ede07af03dec1f7e07e4023f023fc0c280eaf449f95ba10ad251e942bb01f250a4007e6454f1479d085c043008032321c19ec0680068b814f914f6d810533b578a47a758248200228bc09a204d22c2d36180b0c65867440b03b6ec2454ca515360a9f0733d86287a75833a43181e32c1c4100111ec880f020402418120f611a0800d8512994a2a6c153e0e672744210200e494c8209400e1a038701cc00eca076e03bb03a79a0595ba2b0660ebf0200223d9a6528a9b054f8399cb070886e039201ca41c6ebc1c470fa219a6b9c66050f1c52d643eaa219a5c7413b80e2a0e2e039c81d900ecc07ae03d881ed40f6c0752477b35ba1a36c88663303578a427701c541c5c0e6f039c81d900ecc07ae03d881ed80ea4893f2b74215a40ae94d16141c88e7049d810c6c07429180bd8155a1ffc0fff2c008393c0e92077407b381f880fd2d80345174f9eabc5214567cf4100111ec8fff2bfaa1020120c0907072321c900e5206420b9f56e5861323ffcafd88619030d03f3d0c84578a4268878e87ff95f940fd4074403b803d7c0f80d5260c8457d12bf021d902e8d5e2aafb88f4e2bc5213443c4423d9afae84812bc521344733cc658af1484d12be901e42020c1e42aed423d9184c8aee02bc015e40af4072103a103a1c1db60ede07af03dec1efc07e007e381f9008fc08ff2bde213443c655eb10ad207c9454f15ec00fcc8ae707d7ad08d14ae0a56153e14dbabd715ea02274e68454f8f95eaf3e07c9454f15e890c9c8c9f464383238190c06766333089e4227221e956842cbd0f928a9e02b802b780fcc8faf682801f416b28297e14bca1139190e08860330833d854e2357142cc855844bbc2839165e8c2647ff15d25166e059c02e2017140b8c0b8e039201c980e8c0e8f077303d980f8407e103f623f6cae9c88e7049d95d9d0ad2043107cba2a780ae04d64056f03f791f4cd0500fb5575307ef210c451fa57572bb00800ebaec2a7c1f4ccd641f2f0f9766b203e992ed4376a1a1d878e854d81538153c55aa71c75751454f0f97821893c9068f15c6a0eb495ac2b74215a4a6ce3e5e165e8c2647ff15c5116740b3b05e3817900bca0729072b03a580e980eee07b701f140fca07ee03f835cc90ad2571f2b74875cab9381d71127e56e847cdb47c50aec0a9e28f3a3f99a7f8b122141c88e7049d95c7dae400fe66ad555b8ab8ad71eab8b54c0a7920d1e01f368a9e044f211392cc2087b3ddd0a9e1f3753fca90f0400450722cbd1ffc56e5428c81468146c0718038d039d80e78076803d401ef80f820f8643e202038adf256fa449d95bf1153c1ee60f728432a0955369add50a0e42b495ba911ce093b2b7581f19631e5059547e82a6c0a9c0a9e19d70f7682b807b98753a24fca7e6be86054dceef820022cbd1ffc56a1425001288128c0947070d01c381cbc073003b283b3c0edc077203ba21dd8ada08a9b054fce81ab5da15a4ad78d6a24331219140cd256a5076b25da82ec456bf2b560a43d0ebc8b97021f04c09bb501de10ae01da6a7e63a7aad640e9e69f9b4fa80ed2d02c43b622a7810cd485e141c893b03b4a2a78086456abad4552ab178d08f64663a575537b286480493973982a7010c45fbc043109730400447b23ff8acac8435021b021b80870070a070d81c580e32072003928393d0e5408fa2b3a838dd153c5678039635a190ad205762b31210c870bc219859c08c9e4322833dcacf60e3a6b2d0385d127e09db8429176a0bb10dda8d10c15b010cc52ba59c10a9b1e0e238dd10cc2ce043272327d190e0c8e067d83438198c06760597a25d90a500a8e4533a16d88a5cb3810c9c8c9f4643832381a1c0cc6033b56358507224ec0864341a68710400447b228391ffc55fe444f8114008a20e16072f81ce01cee0e86074701d251d2e56172b1722a6c153e0e7b6b18224ec08640474465321955190e064806870331c19dc0ada0597a14d10a6ab46c19be8b3e872da24fe777c2839ac3088e7049d839ed08640474465321955190e064806870331cac320e9b547e9085113ae09da07372f8e039ac15c2954d4fcc72dc15a4ac1e0e7b454f14dad11ce04322954b7a3854d82a7c766c8e7b6b020396d0aec0574074da1d010a414a5a141c893b021914a941d368ae7a0750a0e47ff1561111ce093b2af4a1fc5abd687ce454f010c8a93a3dff273513e810a4026dc52f42295da1f55301153c1f3aabb254c0454d81538153c52902aed01da81ffc0f9a43e503d580f7434d15a5e0f9e856dd5a387ff015a4ab9087756ae9a4966ad241de50ed4cfa1057382a7808641e0f476d2f7fc9cd44f66687d558d6adea1f31a5208a9e021915018153e0fdf47d3a2b9d4a55568cab5455ac2a0683e7915ce55b442190a3f54abc1c700e7c07ca07ab156b5164c0431a05b33cca811293a421907ba854d82a78400687ba07cf210c5024410c687a54dd86356559b464321919190e0c8e034852acaac9a321c195c069418d1263dc0cacd0757c9f0ca603480c6890cb4864a0697d2aa8a85a3ff8153c04322a030f7fc0fe4b37b4573cf6787ff155d40e50074a075ba24fcaaf4857603f934b547cd43ff89e04540443ea22a6ea8b55598aace554b454d81538695a556a2ab5a395c1d355466525755a61c3d55620eaa893f6a550a9eaa97056929b5a2a6c153e555d60b114b5457acbe31a37d17955f2f821988252532c0ead073129f98e9f87ff83f3c0fd40e4603a201dc01ebe07c003ef0d1d11fff540a1ffc0fff2a6f15458aa7007e803f4a1fa81fac07b02a9d154f5a524886668e90fff29949540a8c1c3ffcaa16c7ea1ffc552e03f801d281d6e87d4449f93c0963f4cefa1f3508f743211549509100748074d0f07c0e7cd329a70355192a90a24fc9fb954721d6c0ea603ab22a7ca6534fae127e53f367ead292875d21f59153f4fce0a84551145e39058882521f3a1ffe550958fd354290c8407ea296a8f9687ff550687ff109b4aa0a07f09de10fff2a809406110cc3e5a184ed4fa4312018940e900eb6449fd4dfaa7b23db81d4c893fa9cd54f4449fd4e8aa7814c68a81653f3a9d154e86a7621d300fcb3bbea9d24eef609587caa095873e83ae104ac3aac23dd1ffe0916039d01ec11d4cc12b9f594eefa57b0401447ba3ff81ffe041204130122409140e47472701ca11cac0e57038621908127e54c74f0721961191c06460bc514d52806553041c768a9f29948d34510cd456e82561c72141c8ffe07ff8239c127654786a57a391d1c9c0728472b0395c0c84549d021885ca42a6d5236a8bcd4aa45170190808633e7aa94e8bc72a4e87ceaa5221fb8a93a1f32a94287e52a4e87ca87ff1526c0fe0074aa9390570a80d04319ebd549847b714fdc7ab5521008622c521eff952489ea35236165e8c2642f201794a9184f25a81f040042b8146fd182ed10b0a690400442f0216840bc28bc09a2547c03b5151f80f7551f608633c96a524d346086405701eff941d029a43ff81ffe31fa2a3122f1c1cac074c07b701f140fca07ee03f821fa97974043120b103e6da8c68a9f03eaad005a3c5433a8add517ca02c84322a17545d0218d018a9c99503408622c522735054d8527407cc2a07a1da85fbc3478633c935180c9c8c9e464fa321c0c8a0c8e06430325c195c0cd6067f01a081a340cb7068f019500e7c0efa43e503d581f3c871c1a92150cd170c348c48400d208dbdcc68911ec8a0e4597b504c15ae05512a0d0269ca82a07956a110121510f60458027a0d1a951e41001110e046902c305e65599a845a052d8817850733edc11ac340c427f342083cf254d0dc9c275c13b4079e685c8795a94903d5a8adcf97c0864d19aa652073e6095d38187ff1500878fc283912774e621ffc53f31d6f0a0e69f914fd91276078829fc8f1686432321c0d20305e086252b368f10432a0f1532929b581d45127f4af60a8453d2455394fa0a65253ea0753d3bb98c85183849f815d295ec28391276078802188b1487bfe079029eca28bc09a4404167a894f680f9d4e76a36c3beaa124529029e994f5178447fe6a1af460e9ea21e2aa78c8a2f2994a1e2008620790078bb01050f22539429ceb46d8a9b41e200f205390449b81448144e0516049f81278127c53b6075d03ad81d4c075569b5d381a9d134ead08643dff03c894a40a7340535429013e8451fa3eee0f22529029d201da80862293a14140792a0b1010c69bc54e4ca520539c07ab0c6468c1c1daa9c04f97c0864f08aa72a07c85f2f810c87bfef9260f148520a70907ce5f2f810ca84941d800f22529029bf94e01a70c0f5b28c1a10c8a57a3aba0a40538342193e69a95e83a9810cd460e0f74f6c6141cd36b60b1010c411ce093b0feeb46d89ebe69260800885e042d0205d190c86464324a321c191c064a034852bca9b414d95a6ce1ee61c6e8a9e0433524ea9b0a3e5d153c0866a42753326962224fc0ae80ae629ac23a581f36d343a3e35353470b038b80e4252d50e39534f43a101f25a68747a6080088f669a32227c08a004510240839ed10cd4aa6a68287aa47ad22a7810cd479ea5aa07ce15eb21f280f9807ba07ab01da8a66e9dc22f1551be68db01538684ed28d1df51795454f02198a6580eaf03a91e2282bb0c7b91d37479e099c0a2f0268813480f100712298194c24a6388729070fb39a910cc38de1ffe53181e37074c295e875ca98925e55a618886602bb03f99fbad4c31a57a874c039f2399910cd39aa0eb8075058c8ce6a87ff81c901d1e0fcf43ad340aa95ec30991ffe52f4430c818680e480746074783f3d0eb4d2bd42ba015a40fb4d2951f2f0400447b21cd0a5a0d2cf42b494ba5086c0e37470fa2199da0c3099a5be8c2f030c03a581f36d1f1454f0148010cd46fea5a852da296b21ea9a5b03bda0f92877e4433010f9d99c1e29153d049e0e648e7b421f02199ca743ffc78dc100111ecd2c5421b01ca41c6e8e1f454f021980ad8ed92a57a075c075781d481cb6075558c882a79f2c4fa1a131c1a580d134aaa0c9c8c9f4643832381a1c0694034952aa83272327d190e0c8e0643032b80ca8c68a0d2d4aaa2ed2178a31eef93e153c52a5291114a7072dc2839165e893b023ab4a69194c8655432b214858e8424fc7d0d04fa141c893b0219078f423b414a166942a780a4008667cd30fff0bc88f9687ff03f690c8478220f1485da02cc214e0a4e48c87033081a4012ec8977693ea63dd0d2c8c8e032301a2293342cbd184c860c460d22fd80bf80bd602f6030d9167c96990d2d0598429c032181a1c06940c7b863fd1a4c86480663825d912ee90801a3d01e550f3c95340276013e00a308da7436b234f81a8c06d906db036e81bb4070106fb029bc7eec85e155f4a174016ee5c4a080088f64597b48c5146c051c038c039d81e9c0f7b040703a9d0ae807bc43dcaf9450ce8867646438323819340cae03410327c3c1c12c702272a5cc52ba1112080088f668df34889086c086e070bab3810aec0574064fa1cb10e3c8c8e033b3c59820022839165ed2134251025181d3cd02c42ba01db1133e3c594677a19280cc812ea080088f668fca114008a208a60240812080e8c0e96072da15d80ae80e9b43a022cbd78b2cad9433a217b0190e0d0e034a0f934167c8a565d1d51c628f3947a4a3e251ef0f062c7b815ce3aee0eb885740fb90a0e68f5a15d0632d046e141c8f5a82370eaf42ba0faf847b22839184c852028e722bbc0af2057a07e3818501d5e857603f334761133d46da1ffc3c59433aa191419ee06810346029ed0aac85ec0b9d0a0e68dfa1ed4632cb4c542bb01438637e3dbe184c8619030d01d690ae807da429004b1df34c5e5557ac8f9b03b4839ec1c6e0f9703d551b5821f3b45820022839133e07c920b114640349a887a043d946546918d1a04c7ba1a510d2c8c870647019380c8c044e42100817820034630089c84200f752205d190e06464348032380d2c63fe141c849c1912a5ab033c658cea310518c15bc2e594f0741939193e8c8706473aeb85072143831eeb4784c088694850723ffca2b68937024e024ec0a1c0a1a0f0725ab058a40658464701918a2de07ea1e11025d912eeb47a2c67500c68b633f7074fd4584a2d08e7a28978f77a8b2a1d3099a21cfaa1d8be861a9521d71e114100511ee882602450395899a2d346080288f76882b4419a27884120413010e410ec048a072b038eda29892c7162950d2850721c31127e099f1eff945157caed3469f608e5a5bb5237692dd48d3e04fb817401b0c263a0802d133441383bb8a26a0e9f449fcfdc89638b14a86ad44b90f8a07ba4963a231a80c87548507344a90fca4a960f9512c71eff8b148a210d11a0bb105da8a23c8f9b5e5ca24fca2321d72a1a43c221ed8a24fc3aac1d3287841001165e8c264bb50dda8a1aa85e402f283f991f368570029a2305d0a6a94e0034821488b21c1f541cff43b6a204283a141cd0de28808267e80c543e90fa29ac346eba35181bec2bc11e3512c71629143d978441eeaa1e2bc220e394f24044f2a9795edd43bd78441cfaa1ac50e9286a81d59127e413e9f9b0c274bb105da80bc4974302ec018990e0886a406b7071ee7f1c3ffc1cac074c03f281fa90faaab5b0f213c221ead34e71daf50d24d24a78543b5469252e521e1527afb90e97ef0d1e10c9c8c9f464383238190c0cae032a143091edc35941ead509f28558d6500ed44efb285c2a3f438f6a0640f254fb768eb040047cf2fadd13b409d703caa1e790f14d06d457d140a108b419e3102f0eee020033bec1fcca8fd1f5ba25d912ee89da04eb83cd962fa1e92a13ab3fa1f37359403b5042006918b482277d81e550f3c8f9e42750a3f6026c1661184e8bc705e702f3c0bd00fdb28448f0883e74bf7868f0908717dc825d912ee8f3743c8a3c1d096234820254013e00f4a84ea028085edc4e7415c0a0e450670a69064a1a4f079003c5210010ae03434677c010884774819038f6100b459721764175ea672080088f6433a219d919dcb20e4643832380c900cae064f8195411dc883f637304004597a1468146c080e05072267c0f728adaa0950a9f1c4525d882ed405d81bb505e2847b229990ce8867646772321c191c0648064d032b8193e065514b98113911dc892708890400447b2114008a20e7b43a0239f908ea852002940195514cc864819dd2972571b077842bb0e9e87ef215d83ad423d90c9c8c9e464fa321c0c8a0c8e0657032dc0ca8290d4507221ec08b004f41237093f7d0d0fff03f5347487ff01fc00fd812c707ff13bf00800b37b42010f884a85c28391ffc0937049d828683c1c8cae432c2321c191c0674034413ff09f3c87f244ed8eb7a7e413fc115360a9e27fb33f727e7c3ae81d4c0eb603aa01d601d3ed3fa9fc4075c03ad03ae81d4c0eb603aa01c300eb00e9f039701d59153e3c22675d4fcc27ee13f651cae0e9a1f4307d6870f01cc47d0c3b5e9fa0cfd127eaa3959e114fa18827c87d103d64eef83a63e208bc881c700e7c3e8684c10726074781f087cea3e9a165e8c2642a1015389f7285c502e302e380e4c0e8f077301f841fb6075a66b24faca7d513ecc3aac221811b404b2052d884783b501f380e7d3eba1cac4e6a0e2107ca038e109851ead3bbe82148bc7072b01d301ddc0f6e03f281d719ddf042257201de61fce8ae71f750ffe07ff81fc00fe2072803a501dd41ece07b407c303e1c0fc40fc603f603f680fd2cf6542b4828391ffc12c727b8b3ddd1276050e0f0723add195c8658432d215d0190e0c8e032503e691f6e86900344034bd65cc3ff89df80ffe16290f7fc7c923e6a1ffc31fa0a85a1fc9153c057605738ccf97bfe0eb747dba295d36e53c759ebccf0042a703ff8823a3e6a15b73d5a1ffc4f50449b824fc1d6e92c707ff13bf27aa421e89e74af6e58a43dff0a85a15c1f24c28391ffc0f9a454f13d291434f962080088f647ff13bc80fa8cf0242b80d0d19df02a6a447723238107e08cf064f819618dc42cbd15b6046a047723299194e8655432b26160190e06450324019280d280cbe06638349c31ee1c7144bba2d5860d4d1e10c9c8c9f464383238190c0cae032a4efb87ff0c7e80fe4cf0f678a03add127e3e86277907d4850723ff812760f1f42684f0b850723ff87ca6899e0f050400450723ff8133e4f031997210087c423e6a1ffd3bf21ffc3e861d6f0ffe18fd23e69153d3bea153c3e6a15b6c68a141c899f7cad0ca6432aa321c0c900d0e06773e4987ff0153882563e6a080088f64507230999d1889db0276027589d744ebc42050114008a204520240812080e8c0e96073da3a6d0e6a8e6e44cf82198631240e646872343d0d108c870322832380cd80cdf033701a5831ee4ec22762a283c13fc343f09b30a0e46132d1dc27142839184c8509050b8138968801366141c899f9d733fe70ed34e94020033ab510cc085f042d81ee40f920f9b07cb83e7982b6205e9d4a179143dc81f241f360f9703caab14a111423d9184cc863274ab3a690af00fbf07e3811f811fe46e21e5d0c26674aaffe5185c4b8e1fcd0fa6961d0f4e03d881ed40f548f6f4793a3ce910cd00229cec84ce02688399c1e1c078c020022cbd9cfa84a204a303b590ed2886617ef04b983c801e380f104e7707c7a219a587504accc0c28399cd285c4074701dc80f6407c103f001fb81f4e87cc44cfc12a825f3c3b820022cbd9cb884a204a3039780ec80edb076b21da510cc0a0e44cfbfcf847b230999ae4848404ef013c009e20e6f07a703d3c0f6207b5047d823f80c2a061603d523d5d10cc0a0e5a62a143814344e2045dd817787e7c08f747b7afacd6ed485c206ed2376d0ddc8dde46efa34f80d4006a206a301a900d4c06b006d381b880dca06e903828355c1abc0d76036d01b901b9e0708035a838180dc20d479063359426f68fcf87d6684be27062321c0ca2065e0330819b00ce80cf6068b81a380a5009774533a5c2c0a4136a2192e0cfb0687034680a500ffe26fba19d519de86450325033dc0d18066404bba25d92e164db344430259c174f351e165e8a6758dda14880a424db3459f222180a8c8abe3fad4dca5f97025dd12ec852826ef8b3819b12043c043d014e81dec8a6749e8cd9d8443011289af24dd7077b2ab8d09540539598d04be1f2ba19d10cea8c87032283438200c8cf71f9ba14882ab0856e560b0f6f5f59a12f89b488886054303c399b6685220533a19d119de8c870325032181a1c06640840025dd12ec8f275a3d0a5fc79d44019190e0651032f019840cd8067403470299d12eebe7d0290812b911760bdf09b32ce0421e021e80a744d9d4643819d156f4321819f60d0e0803220f80a540a674677a19280cc809774840025d91e4e8f0e5a3d0a8b909f00f3a42c21bd48597a10f859c0864e464f2327d190e06450647034380cd206761571a14e41734298414cf06684334a321c0c8a1006433ab5d4821f30da850722cbd184ccd3f459b817140b8c0b8e030c81d181f4c8f9744330267c0800cd4626a82321c190c0cae0f070d1e1193c8645067b93550151c852a040ba21ea6a441001110c2cb626a4081785072193819ec2b78449d1351d596c1e2442910a7e82940a8e867da19f9190e06450327032bc3c1cade290b8860925c6130cc9a6c8519073b83df80f8b1756080088f6450732a1c998cc863047b2309999b88aef02bc015e81f8e047e047f81f4110cc078c45072267c11eecaa31aca0fd8c12ec89774258927781e7eccdd03bf3339108784d02048baad511ace86b4435b325c50d440d3e0350035180d4206b206d381be01aae0d8e03610c28d78bc100508dc4cf1435101a840d640d9606cf8c1a408f084e6420a21351107c08c718f38f1647d7c309d0d820d8f036a81be81c0c051844fb8189916342f1742ec92a0984ccb381110c31e71abc8d5c57e94895a6ac5043e6ca112c71f2f933600fab049e95303e585624232190c8c8c8706474b6e9f65ab121190c86464324a321c191c064a034801a580d12f942141c979143dc81f241f36099f262b83be99932843c043d021ec99702c5238b54864447ba216c3e3cab7c449301a88122e86a103590359d0d6886b646b7234f80d400d4603520353c1b0c0da7037c0355c1b1c06c203820c28c5e2e2c4d64b8a1325620423dd184e878a60b1132090d4406b503608363c0daa06fa07030245d140e0518427c027dc0f2a86266111217642f14cbe6590108f7435081ac898ca842c0bc53266408f4ac80448ba1104110e089606b3a1ad10d6cacb4069f01a801a8c0da7037481be01b1c0dcf03610bc5c92e28b1b5f9508f76445908880f2a84f8028c2369d1a7c0d5606b381ae8614609175600b01d821f0bee558d608f64507230992f14ac794643219110c8c8887044b0321c0c8a0c8e03340337c19ec0d16032c033380d2c0485425e063dc09ec2c0c04bfa2879186c959f425c0319c18cc0a5a0b7308f7424301230080088f6648d8100511ec8a0e65c692f2c2f2287b903e483e6c97d6842c260205e290c888646432283238197606580242a7838110e4c052571a14611a7c06d546d721a780d4406a4035901bb008f484795619a22fc09fc0414446f879e84fdcac1847ba2839184e8a1f04fb01244123c04fc2571a3be908f48d3e04cf010f80d6486c0036301c040d44062646eb01be80b28863825f32c79850732f9113ec0efa44cf2fb982208c2943c542839133e4162211106cac5fbc488b03caa25dd12ec8518423001e2968f40da7436aa1e791a7c06a2034f035580d6430a3023c211c580ec219811ec8a0e46133218c961ccbc144fb013e4133f2c9e11ec8a0e42cc230991ffc4ab34577815e00af40fc7047f81850133e4aa31aca014617ec6078c46d3a1b510daa897744bb234f80d4006a20254012c40d3c0d56036001b181bb40d8703590c28c7ea4899b44cb2343917740baf04bd2321c131e8b4f425f033d81a2e043c02d43cc5a4943e58828cca928200a23dd141c859845dd81778952a8486024612b7896d88519051d028f81cee0f7e03e283ddd0f7488661f2c226781434077c5f61827d81ef485185f6025ecc36a41a400d2d0346923a08f645072166190c64b454216021982f2287c904cf85e29190c86464643832380c9c06580242a7838110e4ae6044da3be9087809f6028c21b510daa86a00351035ec1b0e06b204c7a11e90b5c08bf023004b0850732cc02f2287c907cd8267c82c42fde211101e550f1484f917f5214611b4e86d5469f01a880d3c0d56035930a3847b22839184cc86304cf92c39964689f6027c9255d0af03e5857ef4954828c2369d0da886d546d7234f80d4006a2035201a781aac06c003630383c0d700d7b06c3836680d6406ec1851cb0d83e84ab4847ba16619602891f045f8123808c0059442c21255d131e85ae09610401447b21661184c847a423c210940828841a041b81249131e058e1f3d2160412f40c7644cd02dd858728b5a026f1255d0f0a85780c0c2f7fde2cc2839133c043e113708f743580369c08f4891e0a310400447b2283913f64a8795a9056e1e2ca14800cea9715155f08f645073218c955e179143e48267c82c4488b421605e290c888646432283238197606580f07012150abc1fff4467011b008f2879e435821ac9140c0d3e0351111e11b9c2c6e0fab2a5e141cc11b45072267e494423d9141c8c26643192a710af0057a07e3823fc0fa0899f04330d6507ec6078c44bb225dd0a0249de1e7f0a0e609421f55133e086692510a0e44cfb464a547a14641cee0f7e03e2904743dd4100111ec8a0e4613b274918bc0c37253da1144114c0405073db03a073f52781181c0c764707a34f80d4c06b061550a0e46133218c133e4a0e42160219810be085b0bc521f241f360c8643232323d82c40c870647019200c9c0651065b019b00d200698032c01a5819ae1e0e061b263dc94b485040f1508f7650d3292d0b1408de048ba359d0d688d3e035001ac00dca06e90384128b423d4100511eeca25048ba359d0d6886b5469f01a800d4406b006d38355c1abc0d8e03508c28c08f48518445702798946608e64215145484df0237c134e3e5d03caa2f5c26cc14e00b288c764583a17e4118e0c1645eb8795847b2249808dc04854f8f01e7915fc346a5f22308b415ac117a11ee84794358234f81ace06ba048ba2498163409364f8f0110444dd27d42f2287c907cd9058884442fb917ef1222c0f2a8efa44bb213e00962051843c52369d0daa8d3e035101a781aac06c603590c28c4cdc23d9184cc9d64577815e00af40fc7023f023fc0fa0b5941fb1825d912eec9de1f2ba14a00ce8b1e746438259ca684162808e3276a62ee8c87064303439a3d4303818ec84e94d5f8709a0b10f7fc9120c9287ee74914248e9218c9320842c0433023dd141c979143e483e6c133e4162042d85e29190c86464643832380c9c06580f07126a4122e8d67435a21ad50d6cc971069f01a800d440d4603580355c1b1c06a103610c28c12f4099a90c90c274493121913e3c089b4220926650d4406c106c781b541c0c099a428c2189913ee25ea0d640479423d211b811b608ae03cf2f974849c1e5611ee8a0e42cc325a82f2287c907cd8267c82c42fde17dc9088812ec8977477d21e550962418024b8813e00f3c878a448ba146108dc493906d3a55e51a7c0b76037e0c0f8613a359d1adc8d3e03520369c0e08add611ee8a0e4613a267c929c091746b3a35b91a7c06a406d381c100a30862657b7227dc09f405842494b25445fbc412b44bba3c1909523cda11ec8fc7047fc924847b22839184c89262494b24a90af00fc7023f0d6507ec6097644bba15b00a503e5754e5219d10a1c0c8706873f378200a2378162c4325435101a840d643069023ca1051084840d044cda1af11a8c1b22925104ae0fa12242184c8c2f1eff815b18cd423d96b28412b423f01df91e5cbf6369990400447b21144114c0405073da39f910cc4025141d0400447b223dd0b308c2744fd8287c90d0091746b3a1ad10d6a86b646b7234f80d4006a206a301a900d4c0d4f0358036180d9806e20374837dc0e0a0d5706c7036780da406e406e781a841b2c06e0036101c10614606264627122dd08a008a6073da219891ac0594431722c6d16b42c3945bb123600a0c8471229ca11e1136c13520a0204d5919d0afa02c001d0178b2852002b7019d52e2a2aba0b30858e031722d6858728b7602de02ddc0998897a6460011e10ad0855a0aa5040142b2811c00828c8b902fc2231a45ac257808c4137290c648859167047a420e055c847b22839184c853802248267c9128857802bd03f1c08fc08ff03e821f256b283f6304bb225dd0f1884b102540140409988f3f44bd212c862ee898f4643821fd082a401a82c43dff2445af166447c1f55a324f9610fb896bb212e85948bc8a3e6c5fbc097644bbb0600a9a42839184c842c023ca11e9119c08ae04cf821982f14979143e483e6c0c8886464647b05880c8a0c8e0324019b80d2c0cd7061b321a80f3c850190c90bf72127173685038399c90c648614433078a820031f20597c2839133e078a43c801e31f2c4100111eec7cb4205039dc1d2c0e7b474db2061177605de1bb5217081bb48ddb4377237791bbe8d3e035001a881a8c06a4043301a980d600da7037101b940dd2070506ab835781aec06da03720373c0e1006b5070301b841a8e48045851920b0122ec71823b585948200a23dd184e848604fb014618b2e858e031d018991636862e460d817c80aa4453f423801051117e087e2b0308f74613b2005090c480b22e331715186e0c6e0308aa42113ec086690090a1f043312011900c85041ccf459942c744bc850721cc9133d035e8f6cc7fe45038e67850731f7c8c86051844cf8219881ae89f723fa3173c733c23dd184ec27e2192a18990d440701438121a841ab60d7f0377037ec1bfe0d3e03500c1711b1c092e046f0bcd4733c23dd141c8c2742c70126409300b1a058b109f808f0b069023ca10b0133e40d76145818991c0c86a223e10e67820022cbd8f68851a051b03dec0808080e187207b98613a1a841ab60d7f0377037ec1bfe2f35430923639850c06a02edf46732321c764847b223dd184cc6ce42bc03df81f8e047e047f81f410f9287e6639e91e29090c47a022e3311c8882285040f190a0e5bb5217081bb48ddb4377237791a7c06a0035103518133e086603580369c0dd20d5e036d01b900dc23c3c62cb96f2847ba28398ece8bbb1bb5237691bb686ee46ef2377d1a7c06a00351035180d48099f043301ac00dc406e503748355c1aec0708035a81b841a8e3c3c42ca2c28c122ec383450f8281c0a0b1d568c8647644433475a847ba309d122ec630035aa35b90a3086a203520bdba33242839133e3c3c63a6a281c3c64309d0d5206c103620381812f6062642e825c5828c227dc8e92c5cf0f1908f74613a18990e028702469f01a8060b88d8e046f024b860541e3211ee858e238391c608ce68499024c02c6809340b16213f011e160d20479421602839184e899f1e1e30a2c0c4c87014381238191a7c06a0035101ab00dfc0d7e06c7037e80d4206ee0308a18495d141e3211eeb76a45c3037690ddc8dde469f01a881a8c06ac03580369c1b5e06e2035a838180dc317ba11ee8a0e4613a12188dbc85de1bb5237691bb686ee46ef234f80d4006a206a30267c10cc06a603580369c0e0a0d9e06e7838181b2e3c3c44fb014610c740626458da18b918360be60797213508a723594079fafd8c7c82f8e2141c8c27636a91715186e0c6e0308aa42113ed1b42141c8c27450f818e88978077e44cfc5988200a23dd141c8b2f4613214e0089245d742f2017980f8a0f9b43eaa3f998c46467142c711a51090c46a322e2b1395143e44bc035103c190d5206b9037403818133e0866058db19e489d446a7023d2124908341102115c0460079b212a426d42839184e8c37063701845521089e604fb013e41e0c8f3644cf821980952467909b108f76339a249809300b1a024d109f808f284784294010b0115c08f645072267c7bfe3e5103ee2231c1e6cc679026d2136512ae0a17027a06c64242c19b119b48c870322832b8193d09c611eec5bf122f08f74613b18a48c624643028c31988122eaf6e035aa35b90d4406a422d881c103134309d0f20c5cf160c309f80d4406a106a70356c1afe0d9606cf81bb80de20dfb06ff8184918ae4516031321c050e048e074382234f80d400d46035201b940dd206f88ba90c27429c0369d0da886d546d7234f80d4006a2035201c040dcc0dff0376018450c2485945958c26ea2f9023dd184ec5a8448ba30dc0d6a86a28b6308f742431171988e4441142820790847ba2839177605de1bb522e180b840dda46eda1bb91bbc8ddf469f01a800d440d4603520267c10cc06ac03580369c1b5e06e2037281ba40e0a0d5706af035d80db406e4038401ad41c0c06e106a38bf787bfe30a322f8816518bea848602489165c28c423dd122ec38345038790847ba16388bda4373122f048c0d95917940a3089f6027c83c19302a3cda08008c27450f818e80c4c862e42f902f980fb88f3642900299d12ee852a62f90a0e44cfc5c8a1900f7786ab835d81b1c06c206b7318e8613a30dc0bb245b143510cf5167d0c2668b1a3dd91f1f44538b33427e2282818450c24c50e228b43c886b3a1ad10d6a8d6e469f01a800d4406a4037f0373c0ddc07040308aafee1e441661184e86ee06ff818450c24863603008c1a05a7c23dd184e891746b3a1ad51adc8d3e035101a900dd206fe227281c100b28aba90c25447288230866787708f74613a165188f0891f02c0831bc140c0552136d2fb6847bb0ec087ccc53745dd8177887648dda46eda1bb91bbc8ddf469f01a800d440d46035201a980d600d6f06c30369c0dd2070506ab835f81b1c0d9e036901b901b9e06c107030365c0dc20d472190115900a30891e04fb4528850f823dd6146455702ca311e1123e04900282011e912f6042c04c743428200a309d0b1c063a031322c6d0c5cc2a642f902f980b840c1b02a9013508a723457629fa11c00828896f045f813310924887e12f504014224811e560d205684427086782388c2a8274511e50b1c42a6447ba309d8a4e8c370637018450e00a90843520247813ec0d6621a1847a847bb13f484fc45050308a18498a2c0b1b4603818140acc0478448f014611b4e8d3e037e447a8613a37391b9e8d3e03500369c0e0442640a3108f742b3011e1123c051846d3a34f81bb4070157f70c27437f237fd1a7c06a2038081b5459b4189a08028a1f2190112f089ca86a20374037581c0c0b1b61a1210b089d40479423d2afd108e008bf15b406fe8358235991a7c06a406ed33d582cc2309d0d420d4e06ad81ac81afe0d9606cf81bb80de20dfb06ff818450c24c4d44315449d8613a18990e0287024703a1c111a7c06a006a301a901b4e06e5037481be01aae0d7606c701b481b9e06c206b702c6d0c0a318e68af05984613b12940c4ca9080380a1c091c0c86114309234f80d4006a206c301be00da40dcf058daaea10c0a0b9f02d88aefda2bc16610ba04497435101bb81bfe06114309217c457500b4f458da2de86850373a1b4c06e806f701be81c1c0b1b42f0218b917cc05f12241018450dfcab4a069f0d15d84e006ca0367011c409a813a211ee8c0702b302edd099433e315aa2123823c4157830450c8223ac309d1bac0e0657e142a6623911182208c1661184e858202ca21ba51bac8dd7469f01a881a8c0dda06ff837d80c2286124315017c4411e178211ee8c276229a31bc885e061146ffa1c010d4406a406eb035985c3a165211eec43f02ca21ba51bac86ec469f01a880d4806ae06ed01c040d640dff06d70184557f605184603024797db423dd123e0491028c2369d0daa8d3e035101ab81bb407010359037fc0c22abfb06032fb68200a23dd184e8a1f0637814100c2286fe46ff237fd0e008d3e035001a880d48069e03600361c1bac0d6604bd81651123e047a4216010947bfe2c52020a25c62144423dd184e862657ce81c050e048e064703a1c111a7c06a00351035180d4806a6035601ac01b4e06e5037481bc00df006fe06ab835d81afc0d8e06cf01b481bf406a106cb01bb80d840d6e02ca21845123e0491023c2146109ca318e0a0d08f74613a14e0122e8d67435a21ad51adc8d3e035001a880d4806ac035801b940dd206fe06af0373c0ddc070421d910f18854c861143092cac457f643c8213705948613a31b858dc1005184e840e020883e390c22861261dba31b81636862642b3017c817cc046608f10c2742ca231580c4c914a60b943201bb542a6847ba121886c88bbb02ef10a9911ee859845c30170886400b4f46ed2376d0ddc8dde46efa34f80d4006a206a301a901a9e06ac0358036181b4e0daf037101b940dd20d5706bb01c200d820e0603708351c6146437302ca30e0d143e092f0503c3468200a309d0a704325449b230dc18ec88db046f02c1d1836041445530231808f4841c157708f74613a1638162c0b1a024d01260154c0626428c211e160d20c57027d09f88233423dd854cc32021af2126809310ab211eec330450f824bc140e4356148aa34f982e4309d86800594462b018b00c2486fe46ff21c011a7c06a0035201b000d500d8706b3025ec4b8a047942160f7fc58a50a220dd286ea46eb234f80d4006a20380835680d640dff023c2c1a40c228612595882f982334309d86468c372192a1a881bfe0612462b0315c0b2891a60a310dd608378594a178a10b0863f0bee82561eea0802853821632236c861686fe46ff237fd0e008d3e035001a880d48069e0373037581acc041442ca25a1823d41661184e85380308a18490c020636183402d3d1bb48d3e035801b940dd2047a582a05948613a14e00c4cc27e0380a11e91a7c06e5037481bf982b423dd0b308c275eff8b148854e42c6424c011b811bc092e2163a1a881bf60dff0308b0b440c4c86084380a1c091c0e8b7a069f01a801a8c0da7037c036380d8405185852c28c82cc2309d0c2286124300818d860d00b4f437721a8867a90a320b308c27429c10ab060b88d3e034f035580d740dda0380824d90c4cb0a34358a1ac91acc86a0035101a900dcc0dd60380016510c22c2730c2508f742c702c5816340499854b3f730f75412b1f3d0c27613f011e508f0b06902160f7fc58a442886145818990e0287024703234f80d4006a2035601bf81afc0d8e06fd01a840ddc2f352095878aa143027dc0ba0a40678763f731df50c27462b817c817cc0518423321b510d40356a184e86b04359235991a7c06a2035201c040daa0700172906268583a1804dca47839a3c416610b7c2ede18ac2c1e09400e5f03b301da01dbc0ee6077703b5d82561daa18ae189a827c076a03b481f38684e0f5684b9055e16370e7b2129a3e6c84aa07b903d503e5e110c3d3c0f8509421ffc0f6703f603ff8844a3e6a141c8c26611125e29190c864443232323d190e06450647019200cd80cdf0348019b80cb00696066b8783831ee4232061b22f5c09ea0c16426ca26fc50f42cbd17ee3493460b22599a29c2839165e8bd7027a830590c528bfa02e60b3e87cd81ee40f7508865fbd05be82d20a0e44cf8d2b40f94352a43e490588330241ff43511084c1f3cc04d7d6f060920cca10b02f14885b0643219110c8c8c87032283238196c0cdf034c032ec1a6e0658034b0783831ef07f611eebebe184f06b2023ca11e9119c08ae03c5223d911ee8c264613b073c165c86e94376234f80d480d670380836b883bc051844fd8281c0a080917431321230189c0485461b2221cdf1c23d911ee8a0e461322798123c0a1e5efd8245d0f3c892604ff07c78090aab79186d08f6447ba2be8123e41bc02cb21ba50dd88d3e03520359c1b5c091744930281c3e3c0485428c2279848dc23dd184c8c2742c201260122e8d67435a235b91a7c06a0035201b940df00dcf0382106800f2a967202f0a17480c7006264627047e9186c89fb085415348613a14e07cba88c7023802c1d186e2c6e5fbc097757dc825d91df484b103c5305a90d4406a103590367c0ddc0dfb20b781e5509f041800a9a014611b5c86a403760165982f82cba141cb47a5a41224e8d95c309d0a308da7436a234f80d400d5603630c28c133686380c2522c597b442839210090870d95a24e95bc41ad5efec283913b604ec04eb0267c0f92415e1f3d06895629219280c925e2a82b841421f1f178a4643219110c8c8c8f464381914191c0648066f81a400cdc0658034b0335c3c1c18f703caa1e79184c8bfb0cd1a305912cc0bd71a498c3697ef0b1480f2abe380f3d0a9e20999049915dc0e8603b701eb80f7c07e103f2904ac3e8c13b80e70076503d403d781ecc0f6e03d624b1c7cbe0866821712c704333e58a08422f1c1d2e077603db01f100fc80fdb208787d68507304647cb08a1b7d972c484643219190c928c870647019280d2006960344c0d185072267c10cc3c1b1eff8c6ed819ecb6608008a0e4597b0100807cc0fa4251025181cbc0764076d83b59133e08667f9f0400447b228391ffc40d6420501144114c0e5f073b81d180e928e960202839f981bc89db074da267c10cd0092165ebe38459f2198512cc0bfa06438336c4e342839133e0866201203a6d809a84d21e1d8732820022cbd8170851a051b40378c7bbe508222ac018507224e83c1c9b2b0657232bd190e06450327019300cfc0528020022cbd14ce8521029102cf9102e9e24044d2c6f50a74ac5611ec8a0e461323ff8133e08662050215e00af40ede07bf03efc0fc48fc7023f023fc0fa0c0a303f32276c787b01366b283f631fa23f528597a30991ffc408f42f2017940c300eee03e281fc10faac09107f32b2707f00d1e213b63cba809b4005450723ff88102876607a781ec41eceb4c542870fcf81edebeb344edc05685072f97c7bfe2fde04bba25d980d62fb9196ca24e83c1c9b2b0657232bd20f4347a0643819140cbc0cf603301014602ac1001141c8b2f461321718171c059a1fcb0ade112741e0e4d95832b9195e8c870322833d80cfc1558040ba6c09fc5c134a026c1001102e8522192f8a678200210080a5414c938e308f74613a2e180b84376a483501bb90b2c8b2e435101ad41c0cfae609a4fbba1ffc34ad1fb504004597b00d10a340a3602cf039d81e9c0f7b020230e59fee2276c09d809d61ff382198080088f645073008d08a208a60202839f91d36899f02942d5e85072267c08008b2f4613300350bc805e50617818600faa8fe643d223cd959382fde15bc225dd12ec864e44ab812c8b21d00191f7e07e6479723cfd7c823f2e7c71400307ab83e99a324ffe50f620f6f479d23c9d7c823e3843322192819ded11e165e8c265eff8b1485fbc097744bb2fdcd0b8c0b8e02cd01e890f30bf9602590255c56f090373c1d0400450722cbd128c0e5e03b203b6c1dac899f04330bf784bb41001141c8b2f4e3b8267c10cc3fce4251025181cbc0764076d83b595fbc12ea165e8ffe1f768feec0fe0074907b381f880fd807d45eff8b1485fbc3e5719bda14a814ce85210b1a0b3e820022839165e8c265f7c0d3097d6e06a2035081ac81b2c0d9b03770fcac7f143f7c42e302e380c32061a02cd03e991fbcbdff16290bf7812eebf9615bc224e83c1c9b2b06572321c19ec15581eb28817820021939193c8c8703228321819f60cf70aac0205d110c052a151d0b2f4613217900bca0c2f030c01f551fccac9c15bc2327d191c069202b60c179fb903eb91ede07e61eff8b149fb9c1405fba4f0ec3c245491a294d18d96ccfdbc1eae07d068c935941fa08fd107ed4346356f108f64613215e00af4047e047f8fd490cc2866243322321c0c8a064a0643033ec52f28cf706778c6ed6d28887a0225040190a54c6f6141c897644bbafd29190e29794287015b1f9bc2cbd0ce80cf60ab0a166412ced5c61a1c8c87033a3e5785072d3150a1c3f2e04bb225dd0ad831bb5f9ba5bc033a42cbd63768cee4324034981834860c45ab02dbc59f419910c940cef7caf0400447b2114008a40481024101d181d2c0405073f23a6d7e1e07324733ad13468a4b0a3037c237d962428d3e06a301ae81bae2c0102cb22cb90b14f9ea141c843e1e0c01cd51ccea0641a268c28c6242bc1603a02f1650adc067446772a898190e0648044f234380d280d2602872cb98269013441cce0f0e03c60f7fc0f1c3eef43c83e5783c80f0eca9b410051ffc0e7707a783df80f840f8743e2810387dc484d10f1334c243510356c0d640dff1f6d8f9607c7423dd184e861143092fa2c7d28059645972fac518ac0486024c042c908f089b7055b04669f2ba19d119dc8c870324034380d280d267ca1052002b70c6f0ec14160408c215720d6a0dd6070301659165caaa7424d2ac99a6121a880ddc0dff7d3f07b51e1d8ef6847ba309d0a70390b0b5d8f9e9309486124308a34f80d400c5603728373c160e8b1b448f8159823c416610c2486115f458fa500b2c8b2e5a54a1c051a7c06f841250c274374a375d1a7c0d460380837d80c4c862a178d0c274637018d80b2c90080bc505421f3aa14641cee0ecf07a783df80f8407c57cf90520665f0a0e44cfbe76847ba309d1ace0701202d3dda0f753e6845e383a5c0eec07b603e201f901fb607ce450722a78133ef7667bfe14d61ffc3df203f801d240ee80f6707c301f880fd8f90e0d12ac5458a50401435081ac80828846208f53dff02b61d3c84330b1487bfef8721ffc3c3b0f0505205621056c030623069165e8c2645fb017f1a2142cbd0a68b1df429aa14b08a5cd1ec30642839133ef8ce08008d0e4344a321c0c9406610324825d962fa25de165e897644bba259883142198a85c3ff87c543e6a2f148c8643232321c191c0690034b1d7a820022a7810cc2c521eff8f87066f684021f1006af1f0fcdf8850741001089c842069190400447b22839349a887a043d810f835781a9a424e0d231089c8420024a012542ddc88174643819110c8c865e03308337c0d2006450647025dd1a6e06963551067458bfab7386eb038198fe423dd0dd28dd6469f01a881ace06b2048ba11b823cc10050b308a9f1eec21298129c0ece076f83b9c38ee8515028801d810bb4167b04cba1b191b1c8d3e035001ba40b2c8b2e458b984a854f02199a3242839133e3dd4454f3db18200223d9165ebdb144330f6c10a340a36028e016781cec0f4e03d403dec0f7c07c10407040e814ce8674433b2321c191c0788464d032b8193e04d115ada78386ed4044e43e321111124eb57a0f98d4aa080088f64597af4c50a2a051004ed813b013ac1e081a952f6587af884a204a3012900ec80edb187823b1909729bd94493812500cc296ad09c10400447b21144114c0481024101ce01d0c0746074b03a6d1cdc903a0b550399d30f2858402b602fec0ac4868246832321c0c8a0690034ab1d1847b230997ac8857a07af03efc1f8e047e047f81f991e5c8f3f58bbaf1c5190e087a064303438200c908043322192819de056c3c9904004200a1661184c85381ea0a18681ecc07e103c721e89207410230b550176830f2ab5b42f0a2c5c0b5818b5161ca29bc0b780b770b23a1104088c1bd9020a225d9082a04b2040bac895a3e4f4f909dc07b57a772c521e1123db9e5ec23d9184c89de0278823ec1ede8f275e38ac5ec10f4f222695a0400447b22839165eb52a5e8a21288128c0e5e03b201d941db6076e081d05aa809748cc64b5626f65191c049c024a83afd193e04d1044f210f8794c1d7a78500b2f46132f361166c05c505c7818640c34074603f08166858a4103a0b550408c79bc078e4200210050b30853802688176830f2b43b42f0a59900b080b171bb5016b0316a3ca605a7a29bc0f008b77054ba1104088c089a5622ab20008288c9f464381054191c0cae040ba19d83c1c14e0298b043e03c0213480f1c987942c23ca68200223d9798284500453012041d0c0e96081d05aa87998843e79933cc4074daf1140e6484d20733ab01d7834173853fcdda830208afa6eeb0c265e5aa30bc0c3007e5081d05aa9e5cc13443c8469c9087c0f0642691a8e847b230997888bc71443d021ec087c3c884577015e00efc903a0b55013480f1888f742cc2309d580e2bc142ed061e52cf605e1458b816b00ba0062645a7a414d0e02870442de01a881a7c06a40a47a357c0d6406e906b701404165c8917448fafb682002f1f11a1c86894643819280cc206740324825d9102e884634310a0e4613a54d8362087ae1a62a3bd91e1c903a0b5501439e3242839184ebc451e2c069250a1c1a4d43d703bd9207416aa026903c390bb4187942f0a2c5c0ad831bf02e8018991eb48701482d983682b71a73857701df9207416aa026901e310b30abc142ed017850ad80b9702d60d789169e8cf745b3819140cea536e0ad8f02678748aee03f3240e82d54376a10fea13480efc843e72593c2e0d26a23d9184c89de03d703dbd698ab64115502d72809a43bda087c1e1543d703dbd1dec84d2554104ee039c03d781ecc0f6e1a320f568d26a21e810f66c421ffc074a454f8e7f87ff3b47874b81ed80fc8b14a141c89e776ef0401447ba231c08f0847a4238011c411bc0414426a8245d106e04f909b908f64507230991ffc3b4c1db20ef8c775084ee04ef013c41c5c0e6f039c81d981e9e07ae03d903d9d0f6c31965a62a3d5d127e050e08118c5e562f604aa0793a6af009d82ce04220814e00abc31bf1ddb8f5a847b22839184c8ffe057702bbc0af4072103a103a1c1dbc0f5e07bf01f800fc487e4023f023fc0fa0b9b5044f2b381126e093b02870110420460eaf5de1025dd09520f2e42763bbb8663a19910c90064a0693033bc7344536e0a70055e18df83ebd306c86e94375237591a7c06a00351036d81b740dbf0707837180d640a6f05533b768200223d9141c8ffe029c0ed11113e04500229038581cbe0738073b83a181d1c0749474b839f973a8089e5670224dc1276050e050b8110420460e5b5db28c6fc0e8098364374a1ba91bac8d3e035001a881b6c0dba06df8383c1b8c06b2053782a9876ee073542763b76825493638200a231c08f0847a42128105108380abb42ae217d817dc17c342c08a4542eac0b170bcf0c7696038e678200223d9165e886e0437810e0120c0907044d21939193c8c9f464381914191c06940334833dc0cec06920c7b8e3980a68b1c6630d0ffe1d9b0ece476783b444727a2a7c71d415a5d99ce845141c8a1773e90400447b221b810de043876550ffe07b3a2a7c7abc3ff80fc48a9f0fa10ffe03a4a2a7c73f4100111ecb94e1ccf0ec7d10dc086f021c038dd153c089a464f2327d0c8a0c8e0334833dc0cec38e61bef05349ce28e7e0698a0a0e5d088e99c57acbaf84286063dd18ee34ba434a21a550d2c8d2e464381914191c06480330819a01a0c068603440333c08008b2f47ff812f009828b9a059f217f0304a84420210820fc0b102b1e11ecbaaa1d5a2ebc5088404941d69baea844ba1939193e8c870647034380d28ea0a11ecbadf4322832780cc408974493812547598869646471825847b230990d2a0c36458702fd875988927044ba327d191c06920c190a0e44f702bec143cb99d43382191434cc1001184c8c3645fb0eb10158ebab55d60ab8983412321c0d201832165ebab54322819980cd20d0f025e0aff4167c85b50c7fa5ab9a67c1a44306423d9090a8cae432c21969190e0c8e032501a400d10e582080088f645072309908f804f602bf0d2e9751a8c87065b0337c0d200698160482879733a3a8e441f81084751e0c36434aa191419bc0d0603433a8185fb060c8ac28400820023218193406780341034380d280a6e1c808e9e5191c069231ff0c265d3e02b1d17f60c660a010c2647ff818d02c441001141c8b2f4613219700ce2067c034d0b024143cb9a41cce8205d167c8c364210817f00c682b1e63563a171d2d263dd0d2886964697a321c191c064a0653019180cb4c68a11ecba311d262321c0c9c0ca6044ba23bd11dc846a1d270e874242c1001115e5616080088f6450723099190c0c9a06570199419fc0682034a012150aa204f61a5d2c689194e86450334812f00888ac0c041f8108473428c3643190ac6847b211a411dc8ca6432a21959190e0c8e03250339c19fc0682064f8349c0aa208974221012540ac2b9a214bd0cae464381938194c08974f5f88ee8fea023b9194c8656464381929c9742839153c089e562901939193c8c9f5beea321c0c8a0c8e02860279c13dc0665033c01a500cd20cf7068f01a4809780a6e165c8e3994f2c28391276050e050bb9f19ce50b1486fbab38273c68a9e03d507839195c8658432d2321c191c064a034801a201a5e18ff57ad39d603d50b1483c1c8cae432ca321c0c900668067b01a400cf439a2698139ce167021939193e8c870647034380ceca9da7394b19642ba0c6fc7ad410013c1cb2254657210849c4423d9141c8c264577815e808fc08ff03e4a2a78736a089e449d814381d5e857418df8faf8597a1939193c8c9f464381914191c0d0e067b819d86bc4853e429a22e680a440b3e4296100685cd029182a0417f03064100108d40421684b054e73370b9b05eb06299cba022790c9c8c9e464faa898190e0645064703218195c0cfb068701a500cd20cf7032a0e60c0f5407c918d101d550ae82be20f910400447b22cbd184c886e0437810e0120c090716060e398186c8b3e45d301614547c28390938093a049d8143872be0e3703d5023d90eaa87c902ba0b148090a87c8465721969190e064a0348034bcc7fc100111ecaa26044d221b8110c3954164c2c6590ae8394b1eb508f6461322bbc0af431e71abca994847b212040904e5220a400528156d0a6685072e4fd1276050e072da15d01cf68740454f31bf8597a39ed153c089e43272327d190e0c8e068701a500cec0692029aa63dc0a42060c4c090534834a0349cebd423d9141c8c2658fd0e06513bc0a1702860283c09ec09e704f70e3a572008a9b02a702a781c6e39185a79950b87ff01f387222077507c383f68721a1fca695a292b03b50e38c7cf43ff871c63e6a0dfc8dfe46ffa34f80d4006a206b3861281bac1c7b165d083f0889089e432723279193e8c87032283238190c0c970657032e80cf00cfb068701a501a6c0c96067b81a100ca80cc6033b0e389c72c3ffc1c8c07446a932c03165f0e7b071b97299a92352a87ff03ffc708038c8457701c841d0e0ede07af03df80fbc87e003f121f900fcc87d047972d78970200a9f04ed02e5c2ed417621bb50d535bb4c100111ec8c2647ff03ffc186c8c5e1c52a227c08a004510240038581cbe0738073b83a180e888e8e03a4a3a5c1d368e7e423a02a7c1cb6b88a02bb01d012ed4176202900dda82daa8afa302104004597ae22471360535429101484102e8b3e4296053487ff03ffc086a070a070d81c580e320720072321c941c9e872a0396238e9153e388a0d39871e8573b8708597a3ff81ffe05691c33214880a420520029882cf970dc843503850386c0e2c07190390039190e4a0e4f439501cb11c74871e454f85da82f86e10a080088f64242a7ba8102e9a1b4597a16d9a4b41001165e8fff1c2b85b5514dc0aff42aa029f91734097e059f21064102e852c14cf0400447b23ff81ffe0435021c01c281c360716038c81c801c8c87250727a1ca80e588e3a429f22a7c2ed40afa0bb10dda8c084100111ec8b2f46132e0d4704a886e021c0241c186cb69f67f308f64597a309909040c365c1521484167c8ba602c2817f9a67c2cbd12ec89774533a16e0bc64e08d6d28c6ee11ec8c264242a30d9161e0887024b210010a5008d76b973552454f0de810ad237ea42a10dfac701e38085bd887e6850723ffc1c8c872c5a19a15d81276385e6ffa0f6f1c0082279193e8c8e033b31bb8507224ec3c1cb7fa1d770fff1bfc03d7da3a432b96fdac7ba15ce057618cb0dfc8529434581d5d0a0e449d878391d5c8cae4290014a0f094df2c74dc28396fc00e9b03f301cb01ede2c520b94a127012746a6a6f6237cb6f990a56630d0400432723279193e8c87032283238190c06780334833dc0cec34c0429aa14d10a44052c102f37c06f6b0400447b228391ffe0450022881d110aec0e5b449d85d1423ac100111ec8fff04370391959c08ae7064fa1c79191c052030410fff1bd2215d81ebe693611ec8a0e461323ffc15de057a03ef22b9c0aec0faf4757a14801276583a632c693611ec848002409e6d8200223d91ffc0fff1b8ca227c08a008a602400120409040e16072f81ce01cee0e8603a223a380e928e97020283a6d6ec60e7e454f85da82ec4376a0c082d53415f43775428a827682f90290f4cc6a1cd5172e0581025481d010a40611630a89a2342f4816040e80852002ac21a050ad40645033a85358d0d05988613a604130a88bbf462b017d0bab4dd14113c864e464f2327d0ca08c870322832380c900665067d834380d280669033b019c8141c8b2f46132d294167c85290533a12f0581804c1461b214e4174cd732141c8937049d814380a120e5b44ed8dcd91a1c8c8703270226908820e674268b7278597a399d694204d1059f2dcb9190e064e6e530665034a034d809783726044d211040abcc486165e8c26464f2327d0c8a0c8e03348331858180976461b216d816ded7b20b308c2747ff03ffc6dc68bce05e781888188c0c4703950395c1d3407b603f201870187c07f147eb23f9d6d2e07d6454f85ca511ee8a0e449b824ec3c1c8eba46572196513b60c8703240184119ec067a037f237fd14dc0d3e03510359c0e020dd602cb22cb920b40afa048ba14f90b0205201f750ffe07ff8db610e4a07b203f003f690fd0b69707d3a2a7da56c3ff86d968e1b03b303b780eea87795b4b828392e528937049d8d4515ac4100111ec8b2f42cc230991ffc0fff1b4ea10d410dc086f021c02418120e070a038b01c640e400e464727a1cb159c0864e464f2321c0c8a0cfb068701a500cd22c0c0260a30d9172e0b9a059f22d9c6d3e0e3a454f8894c169e8b860b9f290f85d3014a45474da691e9e0f7e6c693696457701eb9b1a4b260b94cd8dd6d145ca6080088f6461322bbc0af4053e4291014c4102e88866bb10a0e449b812701274368303f303dbdb19c23d90b308c264613a3ff81ffe364e5b2b213b809e20e2e039c83d7d1eceb19645c30170813b60b4f5aca0c5ec1bb48ddb4377222691e4e8d3e035001a88088206e90382836380d6a06c1070303c3912f404d1165c0c7f15830862642ef016395734b26111ec8c264577815e00af4d5fe113488866af9059847ff03ffc6c821a4d439083a1c1ebc07de43f121f41170c05c256bb0ffe07ff838b80e720f5f47b3a3d5d170c05c2054f902d9b19238b80e421729564c1a4d8200a23dd1ffc0fff1b06a229c08a80488039c83a1c0e8a874a448701d396c3a0e7f454f85ca5141c8937049db4fd8507215082e528937049d878390e5c8cae44ed811e1190e064e044d211040e6884d167c70ffe1af201f981ede07b803f92d799184cac98044f2ae8d0c9c8c9e4328214a4190e0645032403218195c0665067d81a50196e06690339012f05818097f4260a30d9174c2c0e6bd705850c6b04005aef2d74d110c082e102f07924268ab669aaead728b94c23d9184c8aef02bd0a7f8507230990a5235d8061b22e99a5fc23d9184c857802bd054682910a67847b22839184c8c364242a246d14ec354f0a8b2b19102f08f64507230991ffe0937024e024e81276358e4277013c41ebeb19644ed83c39080084d115de83d5d6b28089a44430d6b11a1c86894643819280cd006490bc6897f8597ac5ec1e4eb17944ab012a8167c900645b3814a4190e06610334019d012ec84c14533a2598172e0520079d23d690a022c6c5a4d064e464fa321c191c0d0e033b2af7847b230991ffe355e4577815e00af40f5e03ef23abd13b6078c42688aef40fa0b57c4443014a9ab0cc79c6af234a16ae30400468721a25190e064a067b01924560c14fa08008b2f459f214a414ce8522040ba40190c888c870322819840cfc097642db054586439006967021519274c193a5f4269361ffc0f6703f10cded2e529e0e46572321c0c9c089a44431a4d8a85a39ec1c6ed5320c680630143d051669870fff1aa403d7c0fbcd1d26a528cc646470327c0ed40a0e5a9ca15a40f5407ce0bcaa239c1276089e454db4ee83e701f306a6a89376a65089e454d81539a72cd4b90a9c07c903d5351f8bc883d580f9407ba69a30f5669c3351d454d85e450f9207aa6a4109370517824fc51fa1d562e528a0e449d350985072d3e1126e093b0bca81f386a2687794e3ba276c74fcd2b41eac07ca03dd01c700e7c07c903d50cebd0a9cbee63c1c8cae432ca321c0c90064e03340333c11349e24425e3305839734fa83972276c69b811e20e1833ae0ead34c51a65822790a9c34e942b481f382f2a88e703b501f301f3c87c90cc08a3f4fe641f380ed4d39a56b61d82695a292b07ab0d3810a2c07ca69a307ca1a68a28bc41643e7a0d6086b246b3234f80d4406a40380837580e000b2e5a548596838e01cf99d7c30990d280d3656c704a912ef064e464f2321c0c8a06650334b4b0847b2121159f428bd21bc23dd1bacaa9669462cbe0a90b46f031a0a1e828b028bd0594225d0c9c8c9e464fa321c0c8a0c8e0332819a4198c04bc0260a2e68c11c16610b4a0f1e42689e088613a18450c248c6e57530b9a04ab04c2859f256a4bc5c10f812ac0b9a04bba19850cc48c870322819940cd204bc09810b2f45b782c3831ac283917ee09fe0270a3059143c89ae134d08f644bb219852d58afde0deca321c08f81a49443d1eea95bc2bf780c9c8977464383219a3d46ef06434d11860d4100120e62cbe0a9cade217ee163d143d343e66930fff1a38a2a787cb4b14868ce6dae184c8c5f031805488597a16e04bb4283915fc09ef1237346315b98cb643c2a6936141c849c049d078392d581a9a46572321c0ce80cf619821b1082901e0f847ba309d0934063a0a0d0bda167d059842f122f19173e0baf169f0d5646aba34f80d4006f80381205b82b631bb8597a309917ee0bfa061b217a859f42fdc17ae30da0878087a043db3f787ff83f3d56b63e9a080088f6421b021b82264c8398efc100111ec8436043701cb108988ae7064fa1c79191c05203b2b11d00bc1054e054f0f8f847725c642b0c9b7119dc91f252eb0469044387ffd089c864e46438cba864f2327d0c8a0c8e067b819d868203186429482b6829a41484568229f6456f05358200223d90c9c8c9f464383238190c0cae032a0205d56be12160c9c8c9f464383238190c0cae032a02b698d142cf90a425d6e08008a0e440ba7c79190c8649449301270190e064a0327032980cc2068904cfb3d38613a38180e12062643011b1d8613a1ac10d648d66469f01a880d480dda0380837580df4304a03800afed82241c015fdcc12960c423d9303e1b2b02272249c679285696797243d40071b100477179587ff8cefc678807e80723b3be99e0a7821153e3e9e677c9b100e391b100f9d33bc4d88073e99dc8cee136201eea36201daa67580fff0e3a86c400f940f9647ab0cebd410c3e7a1f1e97620a852a9687ff81458674207b807eba3eb91f9c0a9f0bb10542835d2aa5a13b409d719cda6ba40f940f5667330fff0d748f9682cc2ce45170c05c205a7a6ba438ea150a1f1f337f4597a166138ea1046435101bb859c20b3e42d402d3d670205e24bb101e59095825de175e0bae1e2d078655ad8f3e8597a2d5c4bbc1001141c8b2f47ff03ffc0fe007f1072781ca00e92074a03ba83d9c0f680f8607c381f881f8c07ec07ed01fa50fe4b33e44ed8276813ae0eb743cd23d1d1276099f16290cd2510f41f1e440ba11a009fc2b73064321911191e8c870322819200cc2066003370335c646a542e0800889e43272327d190e0c8e064301950102e845a046b17999998a1338666e0ffe078fac89409a0c8c6141c8ffe078fa13400f04afb764630ffe19970f1f82b505358200223d9141c8ffe04cf8b148645e3315449b824fc56e60eb759310c9c110f41f1e440ba3219190e064e065301139124e08ee590d150b8200228391ffc3303424e024e83c1cb2254b56032b936560c87040ba19d019ec33041f3504aa12ff052255df2b731918ac9710d4406ee06ff8cb610e028704469f01a901b4e0d6e0200223d911ee8b2f47ff0542d65b21a49443d07c79102e9abc0493032190c888c8f42272245d190e064503240249c092809f60330819800cdc0cd719528518957bab788200223d91ffc326203ea2c9c110f41f1e440ba2498190c864443232323d190e06450647019200c9c0661066f833d80cc0066e033c81a5819ae044e4f0501104124e04941957018490c22b2b107dba3e690ad4c842184e85f21227ad268597a309d1ffc0f9a594b0189913ee17581951a1404646a3d1e5eec851846d3a1b511b5c8d3e035001a900d8c184a03760266d0a922cba165e8598461323ff818bc0504058b82ed8186cb282429082cf916ce0b4f45ad018410bf20c0607a3a25984e3c2839184c8a6745278c9d11a7c0da70374814610b2889e6057d029ed189e287a0a700db606dd029bc54d41001113c864e464f2327d190e06450647032180cf00cf70346033182e90205e1ffc2b78557b8f9a8294812d02ab012ea0d6a06d507ff03e69642e854219270146113ee04f80829a1e69124c1f1e52650400447ba2cbd1ffc09fb02808281c1e8e8917424606a69349a846c043d0205d190c86444647a321c0c8a06480330819800cdc0cd704bb225dd12cc1abe167d0ffe0b948782850723ff80ad2150b42bb02b9c1d6e8fb7449d8c838d39c283909381e0e4f8f032b9195e8c870322819381936044459c10ffe049f82b6875bc14e0089206b506df037581c0c055063f92b0d18ff05358200223d90ce8867646772321c191c064806430327c0caa08ee58dba205d124e087a59c1040058e28b2f847bac7d8613c3ff81ffe179818f887e9859721659554e8a070282101687ff819080c803f5e1ffe31ea07eba15d07ddc3ffc0aea05760fb30674433aa321c0c8a1006467b821e80a4414fa08008b2f429aa14d10a442bd4440ba2db8190c86464643832380d2006960c7b860c8643819200c940d0e034a033b81a4e0b3e4c7b814d116dc18320a420522059f2205d14ac1388190d0520156d053594ca8a678294abea94ca2ae4429a4233c2652b382080088f6433a233b9190e06480643032b80caa08174242a22bc477c34390d1086894643832380c940ca6032c0192411dc88ef4200223d908d2046a0242a22bc40bc14a029a410010a6aaa6a560d08f64507212100ea4893b567d04310433075582188ea798518c5b50a020a0702af3046825602f682192136a080088f64597a10d810dc07290bcd2ce08643832b8f07412c812ae205e087c04a904bfa48ac4bbc10010cc20cf6068b825d912ee970b0259025982d7c5586080288f742cc2146113cc30a542e902ebc169e85a818ac0bce1122e891e04fb011e108f4897a0212811c412de265a080288f6447ba2839184c892602430b00460540c0f18568265912f4898704c3013e0178c84d4054d85acc623604795834811e1126c842c020a21199115c0584185b220f8154e3121187804ec462628aef04cf939398960c4a50f6a0f5749a70f6f8394838e9269c1cb2165e8c265892a1791868cc48c1fbcc2fa141c899f26c30400447b2102408a2045204532ef282002100511ec88f7429c0233811b60498020a21651082a0b0742928231816cc847a42f4810b0616cb0f91880a102408a004520453010157794c3c061d68f4e03d881ed41eae8f6f49c58f3a847b230990af007e643e823cfd0a50056c05fd96b0820022839102c0e1a04cf94f5820022cbd61c6851a051b01c60101c2cc41eed0400447b2c365086c086e039201ca41c74872c5573ace085072c344618c8fde47d321e890ad80bfb61950a0e4597a30990bca07d547f3215b0133e0528164e0adcc29a42839133e0b2f562902cf9141c9b10449d15e1850722cbd56cc87a644cf8b1485fbc2ce1167d07c903dc838dc1cf6076903d503e6c1f2e301d1f1f30aa446d811b84b7c100508920479583481098433c17812638266a080288f742248c27008908414449730698200a1090109e11e611ee84490243024b80932044518298c2311a7c06a60358011e560d2219e08028598429c01a781b7e0dda070781051154c0c765834a1ac50d6486a00351037180dcc06f4036a837580df4051842ca21781160e88c61837a2d7816be2aee0b30853805a7a174516fe098725912c4f08030598429c02d7817ce05e0437ca37d90d400d4603730375c160e16520a7006b0037281ba40dfc047842ca21849156c2c1e080286c646c7234f80d4006b0069f811e54e0411e20d820d8f036a81be978bc1c0520b6c10a0c4cb0360c2508f7438121c110d4006a406af0373c1adc2fb6458d8245d123e16520b308c2742f8831580c54059442f022c6d175e0dcf45a7a1a806edc1c050e048e06469f01a800d4406ac035801bf81afc0dfa035081bb979ac2839184e899f16290bc790d4406a106ad8357c0d640d7f06cb0367c0ddc0dfb06ff8bf785f72097644bba3be9096204a817fd8bf710d8c8d8e469f01a801b0c0da7037c01c0856c4189a165e859842ec81410133686c6469f0369c0df0051842f0213e0173e079545a7a12b016ce2cfa11eeafb904bb23be90962099b4363236391a7c06a006d381ad0b79c5ab1110e6f6611ee8c2757c22287c0a020a070a9a2be5c5f6cafb9077d2bf290dd28d3e06b381c04122eafb20c4d08f742ca216593094891f03500245d0da80d6746b72b1011a7c06a402648353c1b0c0704589b0a0e4b94a24e97d0c100508f0847a421288e682cc216080ba0059443752375d0d400d4606c381c181bec062e42f022ebc09920b4f42d884c5821f0b1e5110e174436050dce46e7a34f80d4006e90c2505948200223dd165e8584058da52c41b9e96ac0350025d912ee86b4025902598122e8b3e4246025683656205e11ee8c27579a8bd640c4caf6817bb22c6d1b9c8dcf469f01a801b4e06b459b72f6e028c21b511b5c86a00352061280dd8165211ee8c27462d813f00b28905c122f0b2f42cc224982d58097642588266d175e0b4f4607816a0167c896603cf211b8274c2cbd0b30870143812381d0e088d3e0350035180d480da703748373c0d840d6e028c2bce1124c16ac04bb212c4132c899b44bd22ebc09f00b4f4607813500b5009ce059f225983cf423dd16362f1f122f08f742cc2309d0c24861157400ba28169e85f105af018994e2a070143812245d1a7c06a006d381ba41b9e0518458d812442ca41b041b1e06d5037401be81c0c2f1242ec81410597085e0498e05188613ab0610c4c8b1b44930281c2d58051844bb227dc0962097a132d0400447b23ff808140450022881148114c04800241039dc0e8c0749474b02018080a2e4f42208b9401cf68a0e42cc214e05d62899f177021768153e16aa0b3205c100bc2950a0c5a816b0169e8a6f05bb8a9782cc239f90a502d5e074da2e180b840b4f46ed2376d0ddc8dde469f01a800d440d4606d3835d81afc0d8e06cf0373c0e1006b50360838181b2e2e6257602281c0a080b1b583108f74613a146113ec09f7027c0245d0c4c84d4058d017643764093644cda236c4b7cad6c1cfc852805072309d133e2d5e074dab9cd0d4406a106ad81ac81afe06ee06fd837fc0c24861142fc8ba380e80ad2642f9018040c4c87014381234f80d4006e906c70373c5d140b1b56bd052002b50299d25e22b1a11ee848605038b9fd08dc08db17400182112de05d9133725120b31040142cc211e508f08836020a2109813368baf05a7ab4980be8119a184e86b506bb81b041b1e06d50374037580df40e0617312b37457108a07028c224d913ee4afa184e873244bd0b2e058308626458da281c0a30899644f3013e809620735425484d88b67c184918ae146210cc39ee5aa2843c021f01cc95b668e7b4433023dd141c85984613a14e05c380e7e42ed02a7c2d54167b0a85059900bc2987945cf817400b080b1704cf82d3d20a686264c5a816f016ee06a20380a1c1114de148f46af81ac81a7c06a4054ba14040dd20d6e022302398165c8917448f847882a1014a0141c8b2f42cc23099184e899f16af03a6d170c05c205a7a37691bb686ee46ef2377d1a7c06a00351035180d4806b003660369c0dc406e9037f036381b3c0dcf06fd01c200d6a0e0606cb81b841a8e0aa616ea2321c19b60cfb0341034381a3406941666a16100b0a2c1842ca230d9186e05d902820ac3c598e8c7647372279809f005f904e3225980e6a84e2459f214240bdc1819089d04014507219380cbc06610336019d0089c8a67450b828fc0a42052004bb225dd0e8084b102572afbd556c04d94503813500bd205184dd901841157686084463017640828844513370a0e55ad839f91cf6852804cf821980b308c2756af03a6d5b1486a2035a835dc1b1e06d50374037580df40e0603848ae2956a8acdd05038146113ee062642ec82c680bc08594449b22e7c130e2563158781114132e9667169f0a0e46ff818490c2285e902fc8b5dd190e064e032f019840cd8067402272299d142e0521026c812b84bbc2839165e8c26467d81a081a1c0d1a034a0b335158c858502b5030d90e80ad2642fa82d9c0e6a8b3e427a8148409b28a67466d2191433ac15b00a6886744677a321c0c940cbf034101990158c897642fe02fec25a4b49056b60e7e473da219859c0864e464f2327d190e06450647033ec0d040d0e068d033dc0cec0b2f42940b3350b080a67429a214840a40056c059f21d011d368b67104f0ab885a4c86a206eb01c240b288afa1587829fd1cdc8a8726df0598437720988507216611cf6ad0942a101768153e16aa0a8501785133e086602d602269169e864e464f2327d16ce0c870322832380cf00d0e067b833182b5225de1cfc8528043302839165e8598567021939193e8c870647033ec0d040d0e068d033180cec2ccd4533a14d10b08052102b602cf91d368b6705c302d3d1bb48ddb43772267c1a7c06a0035101ba40e1005945587839b912cc25da141c889a450d044c847bab3655c44245d09f81462140e04980497014615830abb344c3aae48299219d1190e06940c7baada8597a30991ffc054842b2218c5518c1b555894401927a2299e141c899f04330299d0ce88676464383238195c0c9f0f07295b82b718ff82ec814104cd42218110e7c7a080288f6464321919190e0c8e0327032d80cb0089e561621215085806a2035081ac808f2847a423801051118c046203e42617c3cac28390a1c1e0e4eb58c1682002283912740a170f07232b90cb086594643832380c90064e0334019d00c8c0ccf1624012f011349e2444bfab0a90830052914cf0c8643232321c191c064e032c0783844dcb1c13c1c8cae432c2321c191c064e032305e2844d4226d2e52864e498d978a83512bb08200223d9141c8d0e434421a25190e0c8e0325019380cd006580667019243c1c04bc044da2218110e08174242a105809ec25fe0c94064958911a58443d021ecd7fc11e5106c11e257668a1f0282097151774b1020800842e021808178507219380cd0089b450b84c18613a359d1adc8d3e035201be00e08b0d20b308b4f45c3a37691a7c379a3348178211ee8479423d22338123e049642c20594835a835dd60fc2cbd195c8658432ca321c191c0648033401a20199e2bfe167d08f6447ba1104110e048556008123048bc23dd184e86b506eb038180b28862642c1041bd140e245e110e0b0f0a910a0e44f702e6c260c283909ec8006153e05890bb105428c3cc2e682b4a1302140e08de058b0936825e02e6812b613020b308c274308a1849180e060213848b4f8613a18450acc06020b508594847ba309d122e905345832b8282952bd48613a5e441f1e85da10cd21785162e66920c9c8c9f4643832381a1c069403491d7a8200221e83e3c88174234a94b83aaa15d03e442839165e8c26558682cf90a420535433a233b956e68c8703240286c0d280d26060d218310bd40bf6186d05da054f85e28262a13242f04309d0bb40a9f10fe02cb90bc486fa4b7021a8818ac5e3a184e899a558d05188613a1b540df40e06028c2178109f49c1a18ac189a0b3086ee06ff82d3d180e1846141c8b2f47ef03f980f08899e021f06960113c8b3e43272327917340c870322819940cd204bc55c7052a561b0ae7076d214803b547fe54006a08d2f1f0dd657012b4b102f08f74613a245d56a890534248030dc163616520b2c8b2e48232281d553c10f03e3c892656a90afe12372973444f221e8d8cc146113ee189a0ce88676464383238195c0c9f14b982279089c9661043d9eea869f01a7820a43ffc1faeab5b1f5d0635186d05d004fb8ad34854c22bc23a45aec2ca42d3d153e5daa153e05da0bb105e287ff81dc526348a9f1daf06c4036a81be820a685d004fb826390bc084c90a3106450c890598437f237fd1a7c06a206ed01be8169e8baf0bc10c26453f218a029f423d9141c8c2647ff03ffc09dc09de04ef813c01c5c073903b201d981e9c0f4f03d703d7d0f6207b207b3a1ed40f6c08fb047f018540c2c0642154e01d49127e2add454d82a7c1eae87aa44cfaaf984fba706843d014880898905514cf0a8e455f016d8423c1461140e414e0ad4299a0a021b1e20df0400468721a25190e064a033a01924ffe4148840bc2cbd1ffc0fff02cc814a414ce86754322833dc0d08068c057fa98794bf0abb1525c3279193e9abc4322832380a440cf706630299d12ee85292ab12ae91538815b14ca42218089c856c544d04fa05f3062e82ec85e0821f04c185cb814e40bc085d2151d052814cf2adb554baa5395662aae8597a19d119dc8c870324034381a4c0c1a4306217b09a04ab005582aa71153e299485072267c55901eaa0c74405a153c2abb0d24a21e83578044e42b60a951080094e00210014d1285c25da52fc056c14ca2a7290a54a9c6080284f80463811e108f4907c42128257820a43dbd13b60576155003d5d0a9c12c75497106f458d1496859721659208c849a058d106f8bb1087b443fa8b86205b08e7152803d5d153e2a95454f07aa88119a1785072a94c54ca0f6f547e8aa244006176210f6840b5358a23361ded05690bb505d88204621ed0d0ba40b515bc0b8607ad260410bc485d82f870674433b2321c191c1006464f94e18597a14d10a6a8521052b0b3e8200234390d128c870325019380c92538a08008654033b023b9084414d2141c899f0d24a1ea910f40570152a2100108d408ee432a21955191c0648064f8331c304c113a2bd21002099c04d20b948ef682a70a901141c899f056d828391ffc0fff0f392321c52f286504324019c81a760c7a143d298615158a8d954741eaa09b29ffa135f052205072267c52fc14d654608a0e54c0a321c133e79ca0b682e9e141ca98d11dd0b2f42a4216d8a49ca63811dc88ef54e3a135951041939193e8c870647034380ceca6520800aa07150981ea9543208be4417a9f28328a1949190e06450687019d54ca41001084429e4443d011310c9c8c9f4643832381a1c067614ca07aa820023ffc110c29e4443d020bc0f54a9f245430a7d90c8a067514ca23439190e0cf60683a9f387ff833dc0d080aff0a7d0a0e4597aa78514cc8599033aa33b952fc864503240286c1a3c0d2602f80c1a845f24019190e194608008a0e4597a3ffc10f4082f0533219d10cea8cee54bf2321c0c8a0648050d8343819ee0684069302cf915fe0c1a42d4854185072267c52fc14d208008b2f47ff83c9d08b429814643819b019cc0674067b0341c1a2e0aff14cd8a641110c081743222323d0c9286450324019281a0c0cff03448154453500b3e452d29a685ed012b026c42cbd1ffc05990292017f00ac08544029f229ed087c173a2d3041aa0800a9944344a19280c92046a102f053a0a8d0b2f429a214d50a52452e141c899f2c910a0e465321951190e0c8e064f8267d4bcc17382a0c2839133ea60e0a522cfa52fc29800f55046a200d05284db9050137270674433b2321c191c0c9f044f2113910f40886200d08ee42351ff7902608f68200223d9165ea957451b014700808080e03de29b710ce886764643832380d040c9f096382279089c887b08032249c092a1586113c844e443d8221c8034800d153e294d07d303e7d3fa808ee432aa192019dc7ff6141c899f52951eec190d0400549ea14803c1e887a043d86cac52168817464fa14a8191c06764db9293b137b9e0f82911e65828c81c641cee0ecf07a783df80f8407c55255089e4d2c01939193e8c87064703218840c2a783dd42839165e87ba454f0267c3c2a089e4d2c03279193e9abc4322832380a440cf70663019d812ee89764533a16e0aac423dd184e8d6703808245d0a0a189a153e1762178d048542340474844f2113910f47892184e86fe46ffa34f80d440701036a907e8309218b91bfc86a00e0d040142cc214e008920512051381458093c093e14402146414740a3b028f028f80e320e36073b839e81d9e0f4f03d483df81efe07c203e28103808220b470e3da359d0d6886b546b7234f80d4006a203520353c0d580d86037101bf81aae0d5e06bf036381b3c0dbb0384036580e08087f144401ee9141c8c27422482a785122899f0b9481df1515a85d0144fa1899162e058a063703ddd08900472030822b68411a078947bd293310bea135211ec898f4254025dd0cc28cc64b5626f65190e0c8e023e0221c193e16613dd50c274224817700ba005de02a50189908900c7643010301808e404d512660789921ba1849153e059207bba2b68411a0f7a42faa75a82b482b9c164c0b1f07bd282341eeea1420f1308f642cc230990a702828457702bbc0af0057902bd01c841d0e0edb07af03dec1f7e0fc70e3da359d0d6a86b6469f01a881a8c0daf037c01b800ddc06dc053781fd5508e8ae7059302c7c0b2207c942a903ebd0ff08fef454f03fb90a4007fe03fb23fec1ff407fc07fb83fd80ff407f903fa21499170c0b5f178d284203bf2a0ed15360a9e410d283e42e1090dd0b2096ae0b308b4f45c327bb850722cbd0b30899e021f022790c9c8c9e4643819141a1c0cf7053fa2e5c17340b3e45b382d3d170c9cfe080288f74507216614a768a9b054f82c980b20059213e4a177817760b8602e102d3d1bb48ddb4377234f80d4006a206a7835e81b0c0daf03710355c1b1c06b51400210d408720876070b01c380e340726072b02639253c100511ee8a0e4613a11244fa8270853a309f794ea01c7b42be01c801d0c076e03df09f75133e2694078d21f614fc485f513a9a103015b4173d0224025d90962266e08028538055d2640455bc1f2902cc28394ea01c7b439003a180edc07e103f288cd877f423dd141c8c27427901c580e70076503d403d981edc25c5466f2648132ea9bb14f6827b713dd09ef84f768716039c01d95380c10d41c2c070e4f5327af0b310720074301db93d4c227c0e1407304f530598438d01cf00f5007be0e3da1ad50d4406ee05a7a2e7d38ac100511ee85984613a9c04258e2781421c821d809140e2e071da922c4f160b4f46ed21bb91a7c06a206c301bf81c0c098e4308a17400c4c8c06038a22b6811ac815e184e8b9f02f0226391b0c8d87469f01a800e020dfe4e1908f742cc2309d4e880b4f46ed2376d0ddc8dde469f01a800d440d460356036bc0dc406fe06af036781bf406b506cb818490c22a70853a309d4038f6857c0310010050a70269403ec217d409a8275942060293808ca15720abc0ada0b9e811c80c10975809cd05380224821fd06c4100511ee853804538115810340a4e02ae09c1115bc85720e7207ae38f70b9f139f29cf10e7207ae138a9c7b83e889c55384423dd184ea72742be09cd917ce9b760b3085380224818491bfc86a003540361c1b8c269403ec22add0b640525043f898f8613a9c544e2c0612437f237f91bfe8d3e035001a880d800701038309bb90df4062e1383897b85f3a7058613a359d1adc8d3e035201be00dfc070402f0218490c22863602f8862683e8a06582f02176431349a500fb0074138f7083608290a0e427701eb1133e26fa464325760d95c2b684de625e8443d021ec3c581e24089d040042910205d3ca80886089d06a806c3a5c5850729b910e2c073803b281ea01ecc0f6e466f0a0e536b21c801d0c076e03df09b2477f49a503ec42b780a40299a08028ace4567a215852fc28394d880611437f234f81ace26930e3da227c0e140730039e03999133c043e044f22b68444e97a2141c85984613a9ac0169ea4a606ed21bb91a7c06a2037c01bf80d6a0e0602f0218490c6c062642f902f9933a4100511ee85985342234f81ace07011345018491bfc8dff435001a881b8c0706037d09a3116be26930e3da227c114e070a039801ce40e780e7f4d77a2b79046c2839086a0e16038701c680e4c0e56494f0c274317264982fa02f9c4cd41c7b471f22b790bb428390b308c27437c01bf80c248b5e02fa02f9c0be205e0431b018990e0886a406b7099a838f68435070b01c381c5c071a0388238994cc238fa141c889f038501cc00e72073c073321cd90e82899e021f0279c15bc8d260b308c2747ab01f2840b28d67435aa35b91a7c06a2035201be00dfc06ee0382018490c228b4f45af017c4491817820b308c2745b382cfc4bce25f8131981f2840b28d6746b7234f80d4806f8037f01c100c24861145bd018044c1a1782141c8b2f531389875086a0e160387038b80e340726072b097b438842839165e8720074301db80f5c07be03f081f944bda3bfa0b308c27530122de80c02260c0e3da359d1adc8d3e035201be00dfc070402f0218490c54189a141c8b2f444f81c280e600739039e03a3c0e9825ed1ccd0401447ba18450dfc8d3e06b3871ed114e0456040d256c850722cbd09dc0716039c01d940f500f5647b303db81dee899e021f06960167c8521056d1e0f847ba309d4abc25bf4279038bc0e740f5643d62976d0c0825421e7704014308a1bf91bfc8d3e035001a781aac06c6037901aa01b0e25c545dd097280828a5481e1f04014224810300890099a1e1f0401429c01124131c84c5441d087f8200a23dd4b56205952cea10e410ec0e3b52d6818450dfc8dfe469f01a800e020e0f06c38958c4c7418104a841c520b308d67435a235b91a7c06a0035201be00dfc07080382018454ac60b7a0bc10401447ba1661184e853812c1234f81b5e06e2037c01bf80c228b7a0300817810ba00626438221a901adc1c7b44538115810340a4e056d015710ae4100511ee85984613a359c0e020e0f0e3da229c08ac081a12b1895b116f4060102f0218990df28ada0350085711b8c5d5e0a70061146ff21a8015b406d806e308571149c1572184e8bba02e8018990c0231da0e400722074301eb80f9487d152a2018450dfc8d3e06ab01b180de40f1a422482ebc4a9004480a7d81e8115b408d640ad0401425b0266d085217060c0807a0456d014a011ac08ee432aa192019dc14d2080288f742cc2835d153c21eb115688e50498a8876127d0944116ce0b3f1222a948d358686e946eba34f81a8c06c006fb080104bdc10050b308449121ba9139103e06f8437d234f80d440d56036001b181bfe044804bda1845175e0b7f1337040142cc214e0089223eb51de28f84358a8b9f0d6181be50df4a437435001a88103406a806c3837fc10fe098f42d886128200a23dd0b308c27429c01124170c05c205a7a41a81bb48ddb437726b0c1a7c06a003510353c1af40d86036601be01aae0d7e06c7036780d6a06c10703071ed12f4897b44538115008aa081a040f821fc089024cc02f0a263d0bb204b0431322f984ddc309d0bb805d004cda189912de8c062e6f0401447ba28390b30a473421a810e409140e160387038b80e340726072b092a5170c05c205a7a267c1bb48ddb4b9481c491a7c06a00388236181b1c8db2141ca49c119b071082cc2309d0a700b4f46ed234f81bce06fe02e8a18a830941661184ea481124586b140bc48bc645a7a17401bb486ee469f01a880dfc0e060308a18d8313416610df086f9469f01a801bb40d8705a7a13110b60263a184ea44e437c21be50df48d3e035001a880e020d8706ff826390c2285d0489f059851ff22d9c167e05c21222a919535868dd646eba1a881a8c0dff06fb22b88200a309d0a700449121ba2068489c86f8437ca1be91a7c06a0035101c040d500d8706ff821fc0c24861144c7218a80c02189a0b308c2742f122f190bac0b7a02e8018454140189a48782441121c21c2921bc2839133c0e6603bd281e0e3dc309d0a700c3b08701ac39219071ed1ace8d3e037c01bf903ec100511ee8b2f444f8115008ac0730039c81cf01d1e074c0733210f8113c9a58064f22cf90c8a052105cd033dc0a828afa1206017890df086fa46fb234f80d440d4606e7037fc1bae06114593a1804180e2c6e0b3085d605bd82de80c2286fe46ffa34f80d440dc706e7037580ad00b1b164f0a0e42cc28efc47d68b8605a7a41a80ddc9ac3035101ad438f6889f038501cc00e780e8f03a608cd873342839477885a811f086b0c42de1c7b438503999133c8f6a0b308dd646eba1a881a8c0dff06fb21ef8200a23dd165ea16f0e3da227c114e0456039801ce40e780e8f03a6039fd1ccca0d4421f08278113c9a5803a0a327d167c8ade0290032380a52723a475e23bc518723358200a23dd0b308b4f48350376935860d3e10b781be038f688a7022b20d48200a28390b308538022482e18169e906a06ed2376d0ddc9ac3069f01a800d440d4f06c3036380d6a1c7b444f81c280e72081a04cf821fc46d81cd211ee8a0e42cc2309d0a700449048b013b809e40716071781ce00e74076503d403d981edc061e031081eb146ca8b8602e102d3d133e172906ed2376d1dee8f0f469f01a801a9e0d8606c708db10878087f444f21054d5e41311131c84a802ee025dd1334844137b30a0e42cc28af4469005e2437c21be50df4a09e069f01a800d440f5b46ed0361c1bfe0ade05a7a184916bc05f402d881e51098a0ef744cf010f813ce1f22113d040145072166146128d3e034f035580d8c0dda037a82d3d176e85a8119985db908182335077ba2678b94c14e008928ca608028a0e429c011240962232242060267c2e520ef74d62a2e7c0df286a003540361c10fe263a08008401450722cbd08288415118703bdd133c043e044f269600c9c8b3e4643814a4190c0c97040ba2218b70c6b15173e095f037ca5588262c1005141c8598429c0353c1af40d8606f381be00dfc0bc643092184516bc0b4f42e8a376d1bbe86a00352035f81b1c0dcf037b0351c176ea2e0430282c6c412a8ada02fa88afc0828841504cf8815908d404690f8f0795044f41005141c8538022483ced45a209964bc1a11040818087f02622267c09501bd912ef04014507214e0089204b104b7a1030457e887f02fa81311133e0f5b425402b780972a056423416ac8200a1030b5041661456c8d3e037c01bf80bc48b7a0c2306c61059816610bc486fa4351037fc0c228b7f451108f742cc2309d0a70054210fe06b0c44e88b3f02e102eb843da86f8437ca1be91a7c06a003510359c0d8006c606db036e80e0206a806bd8361c1bfe06124308a180416fe0b7e113c029bc450e84f204cb8f0f8200a309d0a7004490313271ed0c540be6040d0207c10fe16cc4bba212c0131e25ea080288f7421d021dc54bc100511ee8a0e42cc2309d445a8b8605a7a37691bb686ee469f01a800d440d8606dd838184474099f11298890544a28439043b038580e1c071a039303958162e1729031327c0c388410d40e145daa080288f75120a10e408740876043b838580e1c071a0393039580a98972902ee0263838845da9113e0730039c81cf01d1e074c44630a0e427701c580e70076503d403d981edc099f0d24a21e810f61aff35d308f74613a883d09e422260bac85e282911e548507216610df086f9437d282781a7c06a0035103d6d1bb40d8706ff82b780a400b4f430922d780b6204c5077ba2678087c783e0b308c27429c087f50df086f9437d282781a7c06a00351037680e0206e606ff82d3d0c2485f12e9d20af184f05984374a37591bae8d3e0351035181bb40dff06fb087b4169e8b86030922d785e341708175c178a0ad20ae702b902c7c43b28720074301db80f5c07be03f081f610a40208d029aa33b90c901fd42e73059850d922e180b840b4f46eda1bb90d4006a2036d036ec0d6a0db710e08857042ec1c7b427701c580e70076503d403d6d411a1eb2080288f750db086e908740877040f1183829c029bc424a85da433505380717829bc2eb2866a11ee8c27429c0861109dc04f2038b038bc0e70076503d403d6d411a07ac50cb03c3d0bb405e2437c234f80db20db606dd029bc0802854c42a5210a4298410050b308538022482eb80bc486f8469f035580d8c0db606dd029bc0a98854a421481700132e223e0b30a15510ae085d838f68d6750b7a34f80df006fe02f12175816f41804183f0435070b01c381c5c071a071f2823471dc1661184e8d67435a21ad540c80d3e035001a880df006fe037b01bb80bc48bc645dba2d3d16bc0636183f089f038501cc00e72073c073fa82343a0c10050a700449108488454428286f8469f035581ace06d906db036e838f68a6f040f8842d0a60088f42ed054a8200a23dd184e85e242ed01760424a17430be4018990e0287024382234f80d4006a4037f035f81b3c0dfa06b70307d0c109c7b422a01154103e096e09cd0401429c011241bb686ee435001a881aae06da06dd81ad41b6e1c7b45378207c111e460e080288f7421d021dc103c210b469f01be00bc485da0e2506d906dd11838200a23dd0b308b3f05d7017890df086f9437d234f80d4006a206ab0359c0d8006c606db036e80e020e0f0354035ec1b0e0dff1077210e810ee1532080285984613a14e008921c7b453782068103e054a42a6221fc16fc05c00447a31d8183e8997431322f9812f4862a0258098f871b881200f9482ca0b308c2742f122f19419406124308a2d780c5406362ea505984613a14e00dfc8dfe46ffa34f80d4006a206ed01bd40e020dc6037303758169ea00905cf02d7816be0bb7455d818e104742ebc787c1c701eac073e410d0bc65054a5d0d0c540dda504f861282cc2309d0bc48bc642ec05d5916bc0626430921c051a7c1bfa0b3086f8437d234f80d440dda06ff82d3d17ce184a0a7006e50374a08e82f122f1916bc0b7a169f0b07164f0a0e42a70802d142c20724234811a8ff8c71ed1ace86b5469f01a880df006fe037706154184e85e24309218450c6c60120b3086b5503221a88170c05c22dc508f6450721420142c08ee46532329d190e06450657032e8196e1fff3dbb0e7f38f70d67435aa35b91a7c06a2035201be00ddc070402f1280245e341cf80e3871ee0a9c08f645072267c11dc8ca6432a2321c191c0cae064f82279089c887b044384858507214e00ad20b1f03d507fe50f720e7b07ab01f280e7c071c03b4871ed1ace86b4435aa1ad91adc8d3e035001a881a8c06a4037c036ec0ddc06dc0382029bc133e201a077d210f8402408ee43c521951191c0c9f044f2225d0a9c044107c7a17682a641661184e9ac505a7a516c0bc48bc642eb19a48200223d9141c8469023507fc509ec7eee3dc61ee83d9b05984613a1764175e173f0c4d0baf0bc50a0e44cf9fdd82bf0117048dc221c0b0c125a153c69ce102e85220a6b0b5617bf0f9e457387c8833a233b9190e0648080321954fe6c100111ec9fe4040ba2178116c08ef46532329d190e06450657032dcf6ec23d9190c8646464383238196c06583dbb0a0e4f5d85e551276150b43d507f307cf414b812ce211e11ec8469023507c783f9c1fb3090b1fba080108b611df0ae703b483e5c1f360e7b03dd03d580e7c071c03e701f280f909ef042a703e3d08621f970f150485465721961190e0c8e0653019183b2e23be08008a0e4597a3ff80afc04590f78a612011de8c870653a32180cf00645040ba7828192c0cb7067b81a040d180a470ee7210650a80855944f782d582e7423d9141c8c26429c017683ec8851004eb82768183c079e43caa178911ac08b7037c223b91a7c0ca64653a19510d7c06c606db036e8190e06450647029bc195c0cba034a032dc0d020c9f0c2f8121509fc1f6842208225d092c8a77053d02c380ab28bde186d0598454ba266d0b805a160b308c27429c07cfc0bc485e142d60516d0c1c0dda46eda1bb91bbc8d3e035001a881a8c0d8606d38379c1b3c0dbb035a836dc1c0c0d97053787c69119c08d603cf254d0139e8518426a2316809f0174611ee8538037c21be51bec8d3e0350035181ace0db606dd01c041b0e06d6053787c6908d208d60235054d00a3089e60f8f07c88112e84410f5fa153109185c52193c9db14322832dcee74100111ec887a043d9013847ba309d11dc8ca6432a2321c191c0682034a0327c3e04844104470225d122e843c021f03be913ec05184282013200c4c85d0131d08f746132309d0a988a9742c201630162e0a4f0563a245d0c4c8c4e027e030d90a308bfe2a690ca611df04310f738f9e8f5f87ba9190e0ca611dd04004b8e88f68f6c0400857381da40f909edc443d022d8113c8c9f464701950477c7738242c10013d960f8f4f66a21ec08b2089e43272327d190e0c8e064301950102e846a08eb1e240ed8844e8200215083d8c864e4b9a8c9f8200223d9113c844e443d87afc2e3e23ba080088f64234820fcb2c42a78080088f64507230993cda89df0278039bc0ec807b103da823ec11fc0615030b03dbd0ea48ae7049d810c81eb485200f4b83d5d0a500a66433a219d9190e0c8e06430327c113c844e443d1b1182a107a1110f408b6044f21939193c8c9f464381914191c067806870325819ee0676020ca299914ac56a63c58044e420023ffc3ce48c87066d81a080d0a0d1f08032162014ae046a021005828158e84e00c010ffe07ff8337c0d380c7a2b490a0e44330788912761e4a4290014883cbe79760ed80f9f4f2a02279089c887b3c490e9b457387408f2c81de01fbc0fe63cab0ae703b601f680fb81e4b420021939193e8c870647032180cec0817452b85348f0a089e820022cbd3c8684a204a3039782e7a12e6080088f64f1d2114008a20475432aa192019dc14d608009e0f443d021ec3c58044e4f188205d3c30321a11ec8a57022102999302612160800864e464fa321c191c0c86033b0784040bc100136566c461cb6075c074f01d681d768ae70f06214803c2c98143c1d0c87033a05358f07a21e810f61aff36210c87033a0a66852b8a668c11089e847b2693c50743ab90aec3eee165e9837184d05984613a1698169c05c402e4017240b940b960312018940e4a0e4e074701d200ee407b203e081f800fdc05a005a3030e8187e1061483501be10df286fa46fb234f80d4006a206a301a781aac06ae06b381af80d8c06ca036701b441b7406fc0354035ec1b0e06d0037301ac80dac1c7b0e81a15a43a541db94ee59c8f843d815f808b2246e0800857602ba03f7d0f988fb64217010c0102e8c86432321925190e0c8e032501a400d2c06893af50a0e496387659143e1d0f0ed203ad912767666080088f643272327d190e0c8e0643032b80ca804854477223bd119e765e11ec8a0e42ba01f311f6c8a9e0290075010938093a0c0a048583e622a78ea0422d840bc765028c414a0e47423dd0a701d6a075b215d80ae80fdf43e623ed9153c05200ebc8245d160e059542c603e9d0a500a66433a233b9190e0648068701a501a4c18f731ff08f645072123009f209f603cca1e0517b6043e0ea0212700a1c0485460d25ab8657423dd141c88e7049d875581f6c9d5b048ba13e413ec079943c0a22dc087c1cf511df08f7429c01218160e1cb20b2b08f64573815c4181e07cc454f074c81e8c9d3a4493073e83a80887a043d81215195c9b19064383e9d0ce8054a45278534844f2327d191c0676029a22958a6dc100511ee8917427c81350139e89ce42150472847ba743011ac09174477227d839ea843e0f030a0e4288028983a081d0f04cf874681d6c857604eb013b00ae80fdf47a321e652d383eda141c893b0e8883d1909d40799484382279153c1f3239ea08d611dd043c021f026383c0c23d9124c07cc446b02a7811dc8ca64ae90654843307cc85972165915f405840e4803d1939e085100e7c8f1e8e5908f78200a265d1334842812df065446470327c112e8441396304004200a23d911ee8a0e4e4a072c01d6c893b0e5a0245d293c848c0248012440b0209fb0283226381f6c878144cf010f83988854e07d3a235815ae08ee465321951190e0c8e0643032b8193e0485444ba1104088404cc454ba205d10ae663a11ec889e43272327d190e0c8e0657032e80ca8048542340125911dc8474444381554b6ac23dd0934049904cd0f1e847ba14e039448486024d01260160e8518423c2231c118c09fa4bc3812c02634100511ee8449048ba5279123e0506423d211e1084a08e642c4825bc0890133211ee842c02188439c75b4723478f410c475b419d8533423dd141c850104cd271e9093204ea04eb82758122e879947efa3ad9133e0581021883ed930b0616a371223de11ee949e424c8596874fa24fc98d43ffc38e08a9f0d880f968d8e0b2f8613a3ffc37761c5a43210145018f60c7e05df03f580f600fbe077fa1f490c4c87014d81034f837b20d8604bba12a04c7c100136201b2043dd06cac102e883e044306f640f9c0400447b22839165e8c2647ff03ffc38200e4703a281dc40f600fbe078da3bfd38441c23449b812701276050e0242a32b9195e8c870322819780d20067e068d852a00f429c2444bba25d92100084604b383cbd095c84f80dea22d580b086f9a2f2a6eea29c06ef61ffe1c1b02272678c0f4284ea08438f2f847b228391ffe049c049d812150eb28cae44eb0321c29501e861df4878a43e503d580e7c071c03b506f88380c19e337750400447b22839165e8c2647ff025dd12ec908004230259c09640795459f21e7909f00b56027506ef5126e049c028706f51090a85840657232bd190e06450348019f81a360c1642a4218c45d3c2c3c24b42c98163c09764840012c80f2a879e427c013a8dea42839198c96ac464701270b9c410050b308c274280814611b4e86d4469f01a800d3c0dda03808383c1b0e041444af0263d17740b9f02e802d3d0c4c860618ed1ba64c08844e8d8807cc820026c4036409b2b040ba20f8110c07ba375108f74613a27d813ee09174313230180bb20c76424c173787ab01da8dc4423d9141c8b2f47ff0325c195c0cba067d83468090a849c02c30235c092c85484423a27fc0b6c2e9e17ce2d3e11ee84f80db0a1bf91bfe8d3e03510359c0daa0518424f1ac6847b26da82d580485465726c65190e0937032f025dd210004ae42d403be90f3c953407cf21f280f2a89d7027c014611b4e86d5469f01a881bb40dff0a2d9b6187ff8f96850723ffc124c049c02272327d191c0cc60dae0f968613a18450c248c0603021b3a8613a11241df4879e43c5254d01f3c87ca07ab01ee80e7c071c03b50275c12ee89764b8124200095004b102d401e5509f01b3943500355c1b1c0dfe02240266d177605d905d7818492f5c5e6e11ee8598435a0361c1bb6091744c7a2d3d28b6093e02e80181020a697b40c2308f64507232190c8c8c870647019380cb00485424e0221c22743ffc2f221f4a180c05d918ed0b3e42570259c25d41001195c86584643832380c9c064602272221840bc100111ec8a0e4597a6ba535781b020227212702d58048544bb232b9352440de11ec8886044390388200223d9141c8d0e434421a25190e0c8e0325019380cb006490242a205d09380442089d0401447ba11580e9c874145f38abb8200223d9141c8b2f4d4d212703578044e424a01108092a0927040ba32190c888c8f4643819140c900661033a019800cdc0d06066b833fc12ec89774d5f02cf90b700b6f0533a14800aa21592127c245e173e0b86178d08f74613a2bd815ee2c9e0d44367e165e8599355f040043272327d2e048c87064701484190c0cc6033b0299d102e884612ed04b44290812b014ce853544d302afc27142cbd31ee1aa142cc816d816de1641095d0b2f459f2148416ac0a67429aa2afc60b4100111ec8b2f4b560121512ec8cae4b0ea321c108c0967033a14ca8597a1661184c8c2742f2017940f208f0642ed061e50bc485e1458b816b00ba014c84313215b00e028c17469f034990dd206480c1b033b80fb885200a6b0b2f42cc230990a701a4d42f2017940f2084d102ed061e50bc4966402f0a2c5c0b5818b505a7a532114de056c05bb82a5d182e8441084b0692847b228391a1c86884643832380c9c0658044f2127012741216141c9a49424e024e8d20422790c9c8c9e4643819140cf00d0e067b829b8d1b4100111ec96ac0242a25d9195c961d4643810800c9c226a165e889e4b9481939193c8c9f464381914191c0c86033c032f80d180cc604bba42002b52970b02cc84ae8c2a265f8cb3c1789178c85d805d702e5c2eb460ce11ae211e0b840b86169f056c0a691986428a81ee40ed207aa03e483e5c1c6e0f9b073d8100511ec8a0e42cc214e0133e078a42ed061e50bc4967b02f0a59900b080b1702d602e5c316a0b4f4a2d829bc16ce0b7707cf22a5d08820446020a21054334619b30cf1212701276048543aaa32b9206e89d6064381e790cc204b212ed0c27429c01124338a8c87032701984112e8977421f012a01df485d0031325c491a7c06a606d781ba4306c07c8429302b582dfe84344276027580f2a969c0f3d0400447b22839190c0cae065d0205d090a88d7024b213f80f3c89d6027501d550f2a8adb0c2c08ee847b223dd141c8c27423e012301274087b048ba225d1adc9780035203be90e0805d00c4d0b2f4bc5210c4190c86464324a1d55190e0c8e0325013b013ac0690034b01a240f2a879e4c7b82cf917f60bda182d0415082908f74ba18178921b205d8048ba5f74b904656532f20f9e4cc005f2109a21e2a0b308b5a28b70c274be42604109a40c5632c3060903c521661184e84d102ed061e52f9085e1458b82d680c5406264380a34f80dd20df70c1b0bef8613a2cb90b2c9836062b01630b644309d0dd286ea469f01a800e0206f40bd2862683dc81da40f5407c907cb838dc1f360e7b0c2b03e79323a842c029c05e2908620c864323219250eaa8c870647019280d2006960344863dc325686e946eb234f80d440d67036c836d81b7406b20537811e508f499304230992a847ba64a1122e8bae02c6181d8c1b01f2115ac63fe11ee86e946eb234f80d440d6703590245d08f2858c0497167c8c80260d90dd286ea469f01a801ace0dbf036c037180f148401447ba16610a7004d102ed059ec30f285e142f12245d0b1205ac02c082a982f7a8aba441d8a4e8c7a87c88597a30991834860c42f602f58167c85fa186d0a0e4bb80c2685072267c30e207954c4a0100511ec8598429c01e2909a205da0b3d861e50bc285e24b3201610162e0b9702d602d3d15ac0b6705bb862d414de0a97422081118082884150c6783be9087c08974c63a11f0bc0413e012bc05d00b6425c4908c80d3e036604de8200223d9141c98ae044ba1939193e8c87064703218195c0cba03490205d090a8c1a446b8142824b4309d1b6c86dc469f035180dd20e072d3708f6450722cbd184c8ffe02f602f58167c8d0e4687a1a21190e06450647019381a360d37032c01a58112e85d40242a30d909280c7705fb0635847b22839165e8598424e024e80a1c0485465721961190e0c8e033081a400d10097743c5213440bb405e142f1216b0169e8ad605b38306916ac2cfa0b3084d102ed017850bc4973042d602ddc5a7c166115ac078a4268817680bc285e242d602d3d2d1e85bc05bb82fec2e60953402c202c5c2356523e141c887b027a015f81174246e141c893b2e950ca64b4586558c2a22e18a2dc60410c248dfe46ffa1a800d440dd602cb22c5c0b1808f74b670c278507213d808b25eca080088f64597a30990984866843352321c0c940678067d01501146e057a05c70a6e859721659162e5f0e11ee85984613a5d0c169e86264b4c01c11165c86a4024f024f81adc245e084025da0800864624d7126a2e050c9f4647019d829ac2279087c54da11ee892e046d823788c1c432c26cc3d681f5e0efb421f11d7829aa4f4465742db859f4321c3274309d2fe817e74bfe2601026348b2e428a81ba5178c8d3e0315174b847ba309d145e049e049f02f19122e862a2d6d08f74bf2237590d440dff0309214542e26178a0bb00b1702f122c9d0a2a04d20375237590d4006a2037a037fc2f4a184a11ee97d30bee82cb90a2c049e049f01849122e905d0dfd0c274374a37591a7c06a20380837fc0c4c8612428a974382cc2309d2f908a2f059721ba51a7c07010313218a80be25b020b3085e245e325d0c16bc5d5a0b000c274b5da1899093c058c2daf06e94375234f80d400dbf06e310ce84dd21b391a7c1b320d4437fe0d40371a11de891b4653a191465bc16610e028e06469f01a880dfc06ee0309217d05a7c1661184e8538061b81760177e8b5e0ba30c2742ec031b82a642f9831345c8459f410c423a43ff80c8406410fe50fff07cb21d550aec3e7a1ffc0f9a454f8f8f86ff86128255081784ab0b3e85cd04c282002217c10b6205e11ee853802248124043fc11241aae0d8e2ed708f6450721939193c8c870322832b80cca06690242a12f009ec13060bc48997437c234f8363431dcb58c1c08313411240a24049e022409968bb388f782e802e7cbab41bb92a1486a2024f024f8b57c23dd0df096aa469f01278127c0d67122f0b9a14fd0afa14ff05da1e1f04b112ed05f2157505984613a1760175c062645a7a38190d441bba0c4c8b07058b8b2783808626856f822dc477c29b82e1625de09a23afe24c2227a2d5849aa0b3085e245e322eb8173c2d3e09a21c46198e96ac4324011a40caa23ba193e113a0a02273e134c138a190e0c8e0643019502dde205e0a7005964374a34f81b6c0dba0537854a821f02279193e8c8e0663025dd12ac04aa2e0516f00c9d058c0b2d0ca6464383218195c08174221048588f98ca68200a20dc083413120c8a1a060b18245e0bb41d82184e853806db036e80e020a6f0b71854a8200230991ffc087a020c0256809545706162e0bb62cf90b2f4327258f0b78c23dd0e028704469f01a900d4a06e906b702cb9122e891f0248041e848ba27d828c42cf9190e343a08d423ba190c0cae082521108807c309d1bb486ee469f01a880dd20e062db30b170c4d06ee169f046a108f0c27437c237d91a7c0d4603808375c0c4c8b170b2d0596482d8701832723279190e0645033c033dcb4d412a425cc1ad00e04405a08920d5606dd0223c54bc23dd0a70091746b3a34f80dca06e905838b2e85a7a2eb85dfc1a25102e864a0c9308f74613a16040b0009174313235b90d481c1213ac0502139d063c186d11f5182f06b5122f0c870d210c8719b706614a29964a847ba309d0df08df6469f035181ace070106eb901a82c10626829c0112410fe04b009890bfb2d1f164b165d0a6e0a7d0c8e0d110c274374a375d1a7c0d460380837d80c4c8b9e178d0bdb060ba1a411a4c8c870324032181a1c0cc7210108c6160f0401429c01b181b6c0dba04cda29bc152e885712df05382cf1053802c6022380b2c86e9469f036d81b740a6f0a990a0e46132309d172e062c031323178186c863c05eb813d4314c25bd1bb686a01afd0c2746dd259506ddc100111ec8a0e4201021e81134889e424e024e808888485464da1914657c34f80d4006e9037c01c08165c859642f0a2c5c0c58189a11ec94ea141d1087089d099b454ba1b250d481b7a190e0c86102f0a0e4613228790c6a04f5186d040043272327d190e0c8e064303318102e896712ed08f6450722cbd29ea15be42cd016640f9207aa0b0a025dd12ec89670b0e812151274087b0af0a227909540c9e4b0595ce8657232bd206e8c870322821e80c9c0c9b0222089a8507219852baa8c87049d032b8ad6c22790a7c8c9e43228cf78200223d9184c8ffe07ff8578511f60615030b057ac12ec866146632331d190e0c8e032401a281a341006464f819c41a740655022725691107e0c7a42ea823b90c1416e608008967040ba40190c888c8703228193819360444089d0400447b2575412ec8967040ba40dc190c84854643821ec0c9c227a11ec866146632321c191c0cae064f932a8200230991ffc087a020c022790c9c8c9e4643819140cf0068c0537029f90a7c86280b9d1592432723279193e8c87032283238195c06780687033dc198c09774ab0856b510f60f972b5314fc11ed0fff07e7a24fc3ad42cbd167c8a6e02d502d5c53f423d9141c8c2644ef0277c50f423d9165e8c26421f02558167c85c505c702e3c0c340a7f4260a2468242c10012a068c870330833d80d20097744bb255d4113c844e443d01080102e864443228326c222423dd1bb486ee469f01a881ade06b502490917828c213a51b4e8d3e0d9d0a0e449b824e81276050e0a85a53d90cb086594647019200c8c0688033d05560206e956103e701f30aa7c1a806c3c23d9165e8c264577815e81f7e0b3e42d502d5c53dc1001165e8c26443d0256808300b3e42e282e3853f41001165e8fff021002269087c153607cb21e791f1e8f9703b501d551df495340321041e8167c89d603caa16a009f01532428c242ac6ed4134409a41dea0f3c85010f150fff0a9181e791f2c8f9703aaa1e291df48a9f083d027580bb4079542f1213e097a4516c0f3c8b2f47ff83e591f3c8f9703aaa3be9153e107a059f229b813ac079542d502d5c16ac04f8053da30690a308afa02b491a787ff0f9a8613a1bb9207486a2031f031fc1c0c189a141c8cae0a7f02279127453da11ec887b29c907aa090b0598436303768133684b5169f14e411ed0400447b22839165e84a203b203b6c100e040604bba40dc198c84854647024e810f60c9f113d07aa03e48485840ba21e844f41001108c042104bb242a822741001165e8534429aa295c0a440521040ba2cf90c92864a0d130b2f465f833ec1a1c0d1a0a5f02cf90a42299e0b3087c509fb8fe68597a299d0a68852102b603f780ef02cfa08008cef43250199012ee89764250852d5110c12d21ffc054642a4214d85d3c283909380887027f011390c9c8c87065d011b024b423d9141c864e03308113911348976449d021e8096440e211ee86f846fb234f81a8c0d67036b0375c969c23dd0d6a1321122f0ffe067d83468174e152211ee85984613a14e00c4c87014381238191c0e8704469f01a800d440d46035201a980d600da7037101b940dd20de606f381be01b1c0d9e037b037e80dc006ee0361035b80a308b2e44f302be809220b07448ba2a9c124c058c024c81260162c13d00a2e21464169e85ba04cd87888a29145882cc217080f742d3e0f74059845a7a16e813361e2a190e32ba0b308a9e09f1051290f8a0b4f42dd0266c3c8416610a70140c464383218195c0cfe034103438283a860905c3a16e816ec05e144cd813a40ba284f802b6050b10a500e3a07d303b580f2c93e84840233bd0c941992080085344677a19280cc8097744bb2128428408bfb02b021e302a8c389c0f4410801e4d05984a06a50150cec8c8e064f8500111ec8a0e438c83d3c1efc13fc4242a24ec10f6227a280e16620b308661033a04fd8280a0fae47bb93f782cc214a00a688ada09fe02d3d0b7405c204cd87928200a1124081c041108b7075482e10b4f8200216610a70060905c3a25dd12ec85ba05bb012840bc284e902e8a13e00ad80534429aa14a00a4207d0267f0400447b21661114c0e77073f22d3d0a500b7602e1013a41d368e6e45fd815b00ac092f10a690c870ce9040042cc22cfc0b4205a802d602d6c16b40b86055301785181e0abb42e902edd09d208ae0963225e909f013b109d2a10241cdc8e7b473f21d181d2c0e9b49aaa2a789c541001165e851a051b028dc0f728f76454f0299d0a8a867446438cfb8597a4e4c0ed20f8f43caa1ea80f920f9707cd838dc0f3c939546438343826de8a5a167d08f649af8a0e854f04e1826f68edb07df83cfd0fa087e649aaa15b00a500c87033a05348597a30990bc805e502f303f991e6c856c060ba136521941a4611ec8a0e49b481cb01ede0fde03bc01e710f4c8fae429404d80165e8d0e034502cf912cc0bff0b7304004597a4d85094404a403b0a25dd219026be269c4cfe190e0cb60330825dd12ec89570259040dc090a893a043d891b8597a34380d140b3e44b302fe80a5216e6165e856c0294014d10ce88c87067d833f80d040d0e02a2a15440a6c056042fe0b3e847b228391c740fa607ab83cf90f2c8bfb02b604ca1190e064e033081a4012ee897643062255c0964050e081b8227910f61216165e8cfe0341034380aa20b3e452b0560847ba1b541bac051842488b2e84c3897a86438c868200a28390b308ffe07ff8209c094004a5025302538129e0e1b070f0397c0e620766076701da01dbc0edf03b8a3b981dce0775477703bbc1036041002d10169023e20e9f449d84a60086212bd084b84bc0968437d90a308d460dad11f30ce908f74613a4b800c4c87014382234f80d480da70374835b80a308b2e42488245d258c1d8211ee8c27458d018e00ec089974363236391a7c06a006d381ba40d68051845972124448bc309d0b2c86e9469f01b180e02062643b0217644cbc267c507423dd184e8b1a024c81899132c870243500d8e858d06268507227ec143e051108720267c11ee8c27494fa18e80c4c8701438121c111a7c06a00352036180dd20d8e06b702cb9122e84900246013101d7c843e092da321c92fc309d0b2c86e9469f01c040c4c85040ec108f6450723099184e85380224830dc189c10970914a27ec143e0431092721ba50dd48d3e035001b181b6c0dba035401ae01b0e0a6f086783af90880099e021f04905091805820249222b824b68c87065701a50090a8c36492f849801dae92690ec10817425509778280817681d8e854c42340110408e88897484a86548587925e82c201d810a0212581d8f064e044f22a783b5423d9195c0cba0242a11a0092c84410443813310bb43b5e11ee8a0e42cb22cb9237605820920a245d133c0d67475f234f81b0c42a611ee8a0e4613a48c00b2c8b2e48dd83158122e8d67469f036180d9810cf04dd03af9214e1d8a11ee86e9469f0359c2198245e0cc486450cd308f74507214e0089211af46a301aa80d8a11f7043f842241d7c899e021f047e91a7c0d67048ba249823760596437621a901b5c051844f3013e80ec48431047b212a412ee8661433123319190e06450647032b8196e0669064f812150984889e422c014f048dc309d1b4e06e9235904fc02c111a88563a1a41190e1a0a0c901956141c8c27429c011240ed48a9e08c1230dc239e848c027e01608165c86ea435001aa00d700d87086783af90880099e021f0124908c00762447b2283910cc04a904bba19852212331a1a7c1be211ee91a448e4234f81ace0917484b91bb8613a11240d4c06ac035801b300dd20b2e462d831580b0009ba0233110a847ba12640b18049a08d5846bd1a8c06c806f7837d8132c0bb70bc30c27436b0375c219a1462184e8c5a031601461165c8dae435206ec847ba14e0089205964374a37591bae86ec469f01a881a8c06a406b381b180db20db606dd01bd41a9c06b206fb036b8122e8a6f084b84625125e45ba0892116e447ba24b811bc108e42980a96847ba4485229c116d02cb21ba51bac8d3e03510359c0d8c0d4e03590245d0a0a1097047ba45bd125c431a0892086708f308f74613a14e00b08063a058d031b8162e0917476ba359d0d688528069f01a800d6006e5037481bf81abc0d9e059724270139c0b07423c211e51d8e8aa7055b010b0878c23dd090c109722910521167d0602060308e6847ba1124226286ea46eb2375d0dd886a00351035180d480d87037a035380d640df606d7044d02128848e221508f7422482478885423dd184e85964597218e8123e0491028c2369d0daa8d3e035101ab80d9c06b2084e0478847ba309d089206264380a1c090e088d3e035001a900d4c06b0037281ba40dfc0d9e06fd035b80b2c8b2e42c20440d123e086708f50c870647032b8193e0485424e089e847ba14e0122e8b07424c01630162c049a0553811e109cc0479476ba2ad81d8e86080216014a00c20077945fd815b00a6886744643833f80d0405510ac10479423d2126080a423dd090c10b20862859683752375d0d400d46037a037d80ba22f1a184e8d6746b7234f80d4806e9037c01c100b2c903b0bc504d221530aa6156f0c5b165d0a070ec10c9e43228cda84bba33690c8a198a132c1d82184e8538022481ba50dd48dd74376234f80d400d46035201c040d500d87037a037d81b5c0626443f9094847ba309d1634049a0313214610e028d3e1b4f1095198d05d0098b0bf70c6b043e02548279c12ee866143312321c0c8a06650334812f04bfc309d0c74058a063702738473413443b042269191c327e184e8538028c213100c7205d10bc30c2744cb01461176e0c5a0bc304d202e804c683272327d190e0c8e064303438198c0977483d09768313218e828c4146120e8137208008b2f44ab812b0102e8967167d04e409ab0966025902cf912b4205e184e86d507030146118b6189a0b3086e946eba34f81a8c0dda06fb041845a7c12b059f41661184e85c802e485e1869f0d6786b3a34f8374c23dd184e890f02c601f583134327d191c19da11ee8c27435a81b541c0c09174313227d80a08146208008ffe03ba03e1840bc23dd184e86b506eb01be81c0c091742cb22cb90bc48582031c0626847ba4094613c121508008cae432c2321c191c06610323025dd12ec84a1102f08f742cc2309d09dc07ae03d901ed8169e8dda480f86ee847ba309d0d3c86a1469f01a880dd206b5070301659165c8b1702c6018990b04245e123e245e090a8817432c23238323423d91ffc0f6703f10485832101789165c8df646a30dd78200223d9190c0cae040ba3d381ef61216

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18661 22756 == neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 100) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18661 22756 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 9 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 100)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b28 : f 28 = false) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 56, 77, 87, 104, 168, 193, 200] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 100).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b28 b38 b43 b52 b84 b96 b100
