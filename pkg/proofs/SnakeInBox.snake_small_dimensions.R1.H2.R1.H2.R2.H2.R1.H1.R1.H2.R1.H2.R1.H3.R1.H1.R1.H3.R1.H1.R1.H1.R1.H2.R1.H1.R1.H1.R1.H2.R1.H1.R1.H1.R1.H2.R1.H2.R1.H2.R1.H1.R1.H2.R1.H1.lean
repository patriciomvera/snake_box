import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 114908697043081) (leaf 114909770817673)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48930482233353))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 119309428007049)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014032031895) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 100617059360903)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489)))) (.fork (.fork (leaf 26940786663461) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128105521160329)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 130304812884133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 105015642841239) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 97926681115941660810297348))) (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 61028331806795)) (.fork (leaf 44535523139599) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041))) (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353743) (leaf 123709085573265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 122610110881943) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 123709622395033) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661))) (.fork (leaf 143870437670901272314216604) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345490649) (leaf 123710025113761))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66527500755017)))))) (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 141303419363537)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528306077785)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227377)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4342087)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424121) (.fork (leaf 4473273) (leaf 4424125)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))) (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cc10415830ac16b6163b0b9d87cec2f4a0a2d0b5a87e3279933b4905908329c2f4e086716f84a326185a1f3b0615825ac15d60b090fb849d2645821f3a9da4c86247982082b0f15830ac12561f3b05b58a5227293228906164a5265492096e98a4c78b42e7a09630abe82df42bda3a49864e82db254930c2d0fd788a2244931e2d0ebe82df4177a0a3d05b68e824149e20498afc831641a921fa9069982ccc2e2608930659826cc5b131e690b744d626142a3fb10ad28260253130a1518c4c26942b59218984008329c2f4e0867136887cec185a3ef11144c5d343ee13c8984008330c3d420ca1065385e9c10ce16670b20820ac3c56172b0615824ac3e561f3b0b3d82dac2df61dbb0616828b43ee2288106668f7c25c132d9114404d8262fda15ed05be4e8263c5a0b3d05be82fb414313c098ae08e3c41a6534098f9d890261856082b18044a0266d62082a9804c59041001200996808762a7fe30cc305b587dac12561f2b0add827ec51023df19b2082df25be33ef10fb885d34185a29f18f9d8c7c618560aeb05844fbc61986096b0fb5830ac3e561f3b04fd830b4145a0b4d0b5187a342b4d38f18b8985e4a51e332a1046a4c3c612ca15ac9078c5c4c16253f71869982ccc2e2608930659826cc738133718bd888dc658620d329eb8c78b43afa0b7d05de8d68272e31e8d0b514a5c619ca164098b8ceac42e812171844982e4a7ce30b1318588f1c26ce31e2d16288d2c413c92a7184c08c9c62b4a0921050a4f1c611860b13064985c4c15261f4b04e58b6c240e3081306914fec614422fb18532830526f6308c30579827cc2e261e930b658332c5b630d2304098590a4b63092b0add4e6c63afa0b7d18d8c5cf4167a3eb18b51856f416d936b1861587cea4d631fa91d58c874417252ab184008cac6185a22b1936887cea79631e8d19204b2c616c217b09a58c56743af924b184098fa42716308c50b214a2c660c238309858c5c4c18261f4b0b214bcc63e961e429b98c296c2e761f3b1c688249266631f4b066585c4c3d260b1304f98d8c272630d33045985c4c2b260b130af98d8c677a209809318c5fd43eed3a318bfa87fd43bbd32318b898262a44630a931e18c7b4c2f612c318b8982b4a686308b30ac9857ca70631e2d066182df43afa1dbd0bde8b6826fa31de913e8cc74416653bd1851087994102933d185898324c2e260a930fa58272c634139d18b8987d2a53a30c2b040d4c746112609b290e8c224c16653ed19cd082df45f421d7c9368c30ac105616409568c34542da932d18eea8219417c93cd18f168330c16fa3f510ebe4e34619860b1506168e64410593f518b3185a8c160a15bd059e82db256a30cc306848578c124a16630b514d54619860b1505708e944161209250482820642d4615e30abe4e94619860ac50ec285a8c2e7a09629628c78b42d3a09e49228c2ae415b138518bc5856b250a30af30af985c4c2b260b1304598260414422b918f1485ea267230cc3058a8798c2f192d918edd859043e56172a9cc8c798c704129918f9587dac3ee121919d10820027d230c1306914ba463c5a1d7d0f6a855f413da32918b4e85b7245230925058485814648134918b1682ee414a22ee10641856b42b16222105c54dc4617720c211eb0830525623162d0f8985a4c132608930f498564c3e160b0b0bc5824d42b5a0c830eda4d8463e2208309308c308474230a510fe84a8462c5a3d61040a830843c42098105898324c1326171305498564c3e9609cb0bc589e8277c30a930ec54af862c5a16cb04e585c4c15261f8b0ec5856b42c7a1eec98f0c24ac3c5616409f70c7f2416d92ee18fda8db862c5a1f0b1fb08224c14ba1f9d1e70c562c2b592ce18fff8a38416b21f590ac74a3863ffe0c670bac8249a7ec3170b0f8585c4c11261f4b0f658c68446c30c130b214f5862c5a08c30579827cc2e261e9304c585b2c199631a10b618ee824cc30a430f498332a54c3089304654c9862ffa15ac9130c5c4c1a653c618fca82f943fe608930b794e1863e762861916087dc260c31e2d0bae8337416d92fa18f168dc84198527a198d08ee86182616430f218320c7b431dfd0ad64b6862d4635a1869e82db24b431de304924e68662421e2c94d0c5af41a4531a18b168230c75420d230fbe823f414853aa184098220c2c8532a18b168302c14161713044982bcc2b160be51850c7e7441430a5d0ad64fc8610c617ed0f9e4dc867a420b6d04ce856f41a8608630b514f4863c5a0cc30bf6834f41a861ee30b514c4863eba0d5d05b64f88662821eb29710c58ac145536218ff6877b416f93a218b2082dac12561e2a9110c224c3d261f0b0585824d417693821860687e3250431ebb0add830ac12561f3b1a60820b24f830a2104c04ef062c561e3a95e0c55f43afa09ed0f9e4f70613022dc18ad68d706132615930bc54e7063cd20ae894e0c34a4130131c18f168330c2fba1fdd0abe4db061a621fff068f879fc2f6132c184c6828b245830c2b04b54f30610020b210b204d30619860b6b0b7d8da025183158d0b514c306145a0b7d0ebe8bd0614c615e30b5149d0615e616f30b898224c18161ff306aa82654117a24409ca0c2f8c124929418ba485ba26283171305d9485061aaa0c0b1720c5c4c15e53641853185a8a4c83099304c04e9061302159304c94c9061986096b067d87dc468830ccd0b5149106147a157c9c20c34c42fce0a970bd8481061a6208a70ed385ec26f0309a5063288e0277030cfb0b514ae0611aa1715066a48e061a62162d14c085ec410fe157f0ad64a6062c5a0a1f0b8f856b27d0317f51740c3534185936818b51856343ee13a81869885de43fde17b09140c34c413be16ef0bd84d2061a6209ef0b1f85ec251031e2d046e82d7416d93f018eea87f925e030d310fff8347c16be1e7f1980c26042f620c931680c2a4c3da5350186988207c2f7e17b09480c330c3ffe2201047f833fc2dfe0c1f0fdf8284c3c2616a29100c330c3ffe161304898344c2ffe0b1f04bf827fc2d45) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2b0b3d856ec13f62881174a484d62c5a1e2d047885a247f8a08cf0fb08f39441ca2b651b4a8777c5102325516aa89d54512a15ad0b0e82db4167a22d504c082c4c19261713054982d4c3e961ed31a8087c2410622ad50ff18cb541752171d0b214ab56570a0b7c996ac27643c8522d58fa4832443f5217450b22820c416a61753106ac5c4c112608730f39882124eab0d330f998ac142e261e9306488be125aab098b0ec585e2c2e260a930ac982d4c3da609931a80826043e120c9104184c9561a62162d06008ac14512a2f950ad68762c60ab29a5054987c2478612f958f16858741a5237e505b682ea4145e0b3d04a48b91412360d1b0615858ac19f61e7b174aca404448936959d8a83004560a2895191285ea410b20a2f043e824fc712b1dd514b24a2563c5a176d046482db43f520bbd042c828ba762b1e2d1d728b45416da176d1df24b456682a1713058982b4c1302350106488d1143e121dd50418824fc11a6087d0f49828bc3e6637e49a0ac34cc15e637e50517821f4127e1dd50632830526fcb0859049485ea277cb162d1492856b43baa098b0bc5824fc2e261593043e834cc13260a2f04c0821643e921fa89d72c58743b7a29250eea824fa79cb15d5041a858d4127e1ddf14b28d1147ac920e59bb28a40466ca0cfa9bb2cad947cca3a650ebe4ad963d7633658615826ac10213d6594928260418ca0b1317208305252cb3fb105798cf1413e53e6594408777c44ca157d1d32c75ec3e560bab0408489962c5a1e2d051e827b416da161d0b4e89c9418022b05155285d143e8a29a50ad685ff4119209a50f2187bb41196089304254a69613161d8b0b8982a4c16a61ed30fe8821446a012aa58b168ad142f5208c90b60856b413161d8b0b8982a4c16a61ed30fe887c246a012725949287754127e0b150408826ac18561edb05ed834543da929258b168d11413020b1304c985c4c2b260af30bc58a622644b162d0694878a42b5a0a2f04c5821f42e26093f05798ed127f8b0c5906a48d9143f520d330f998cf162e261e9305698234c4af135c5840087d84718a08cf051e8d91416fa1f410b20820ac2e560c2b0f95822ac3b76288105d04d3162bf227449262c2784153138c58f3087d84119e15f9062c835246fa21fa893a2c35243bd13b458eea8fec2568b1fa90b16834cc1666171304498262c109615ad0bfe826943dd93e458fa0859025c8b1e05048c4d9162bf20c5906a48aa12548b0c210f1082602448b0cc31eb887ef42d453445864885694142a0af304f985c4c3d262f8585698234c6a023b858f84820c2570b167b04bd855ec3af60c2b049582cac3e56082b0f8d8266c1956179b04ad82eac19b23f049542c7ea41a660b330b898224c162608730f398260419222085846c857627e0b1fc118bc85a3c46f239050eef4ac161a661f330b8987a4c16260ad304698d5e2720b080105c18b5e43dea2ef90b6282de44ff216409d02c230c2bf20c5906a487ea41a660b330b898224c10e616cb0f39823641a460bfd0eec49fe610021f410ee082f042d7208110b81879843ec23e7104678260418b20d491dbc4bbe61002092504b782a14145e085905d087d043b820bc10408832e43cc21f610b818233c7ce20d4904c08ede63f5215a506488c5c246f308010f90859025af315f104084d5e6130225799a808e5e610a21f090fe84c5e6100217210b204f9e62da23478973cc20ac3c56172b0615824ac3e561f7b0b7d876ec7da13479965c82fc4797233b8943cc7e4c2fe617610fca4fee63c5a1d7d0abe85f8c13da1e8305b64cee6198616a11e60820ac3c560c2b0495857ac12360a5b0fdd8586c2df62959049288f642d461d8d0b5f4f2e65c52167a965ccb8a42bd6091b052d82d6c2c761fbb0b3d857ec19861fc10b5087a847982168f1bd4878ac2e56092b0f958586c2df61dbb1d6c8a564124a23d90b518c524119e15f9062c835243f520d33059985c4c112608730f39823642bb21dd90b88857f43d6a16be91ecc78b419860b1505918778c2b0a1d7d0abe835a413da0c290f9e87d8418313ad984618330c13f20d050f0285a8c119e0d63062c835243f520d33059985c4c112616cb0f29826cc3ce60d2305fe878f43fb21de90f2085a4252b3087904b74c5663be2081090accb9a419853e5984008330c162a3b190f08824441a2209710ab885e5c10e215e71b74821e42db209311f34831ac14d6166b0f54830ac2c56092b050d8266c19f61eab0ef58346c2b561e5b065d825ec185a0a2d104c82b1417c60a850b51835a410220a6305708286474120c28904cc330c1172092504f18798c2d453b1986618e06472320cf9057c87ebc10f2346904924e4667982082b0f15830ac12561f3b0b3d82dac185a0a2d18e08c0643ee2201906848906610f23a289c0cc330c161a3ea8980cc7ec4725120199f14830b4145a3cc113f4c330c10561e2b0615824ac14b6167b05b585bec63821f710666834242d461e6304924dba610020cc30f08824441a2209710ab885e5c13ce16790498831ac14d6166b0615858ac12560cfb0f4d832ec185a0a2d17548b5a619861e630631858e272d30cc3067c82be4124921698f468d1027cd316a106734b9a618d6166b0615824ac19f60cbb04bd8c30418592c6993688296a68d32e29052d491a63c5a0b5b0b1d859ec16f637a91b5485ad26f531e2d058a8d8842f492ba98f1682c54145a08bb0b1585d6c3c760ab5065a830742f4921a993548230a7d533e2905164baa6169a16a29b54cd824160526a9869987ccc2e261e930b658332c59530d231a54c204c3c8524a98400832842c8128a98661820ac3c56172b0615824ac3e561f3b0b3d876ec185a0a2d14408d3042bc61d7c9c94c2d346981292985a885902625308930f65484a6181a15be9f14c7cec5c530c2b1b14c20ac7981262984c6856fa74531fff0f18828c42c6227c9058f833fc18ce3cc10415878ac1856092b0f9d82dac729127c98f168330c162a3c891e6482bf43dfa0bad0b9185bfc2cce) (ReplayFast.packedGroup 6 0x21a3846882c227d4730610edd87cac2e5631789d51c21946e212aa38f498234a65471e2d058a8a48a794708c304c58762c2e260a93041987acc3da60ab304e5857246a020d2305b0878f45785232386028249414b635238615820ac62f139238ba2877a25247082b0b95830ac3e561fbb0b3d876ec3e7a0b6d0ade825f24447098b0ec585e2c2e260a930ac987acc15e60ab304c985f9414ca098106b08af0e3bd215e90fcc879a27b870c590ba487ea26b87098b1f6185c4c16a529c384d7826e4758521c3849089f027d872e75044482244106126c3849a85ed27587263d04d74ab0e7f9a09ae9961c78b4162a1edb05ed87aec1a2a0ad51461c2b9416d930c3849288fb44e053f438bb085e525e873ced04c04dd0e12560b6a93a1ce8a416f13b4386618761417c61f7113a4830b25a870a5b06ad830ac3e5632410b5d830b242871dd50fb24f90e12d60bfb109e87dc24c870a9306494e90e3ffe0b1306058792c130209bd05328235248873e03178187d843c0a2e830f1687bd43fae36fd1722878647982082b0f158ca0c1856092b05f6859ec2c36097d0fde835a25d070b3d0f7a87f5c6dfa3cc11941c20ac3c560c2b0495857ac14b6161b0614824941832158506b44bc0e66063e3c9b81c30ac3d7527038add823ec734217429981cf30414561e2b0b15824ac2dd60b6b0fb88761442070d511b1e4f80e19861ef50feb85afc77fa36290615857ac185222fd0b9e8acf248070cc30415878ac1856092b047585bec2fe21d8d0b514eff63c5a0cc30ed682cf44dfa1f610f02856446c520c2b047585fc479821d8d1b9e4dbf65c52091a937ec78b47afa0bed171488bf612360a5b0b3d8a3f4158a20bc9c7eca64413f528fd84928246414323cc10bf0878ac2afa092b0f4c8586c1ad1237d90c887dc27afb362906158296c2cf6097d05be820d4797a0c7d053d858ac14563cc09d3ec24ac2df616a2993ec230c19861ef50bc187c0c3fae096f046c8348c10f217510f5182fe42d460bd9067d85c4418560c6b04984b6f62c5a15f9062c835244c9a20491fb8822cc1ac21e950ac988cf42be615ad06328fc02797b24bd0fb88c5b416d524bd84c28a564417928bd8fa4856942e8120bd866182494120a2b3c9b9ec5a8c3c56092b0b7d4acf652da16a2999ec83c41301233d84c585e2c2e26159305798264c7e020a6504c0484f63d9a17e29f1ec7bd43fad2e3d8ac285a8a6c7b1ecd0584498f67f9a1fd704c48b5b42baa08350b1a824fc3bbe276d13268233c79da2b4d057985bcc13e61713044987a4c15a6098b0b6582e4c10960ccb148e8a274145e239d0f308a56456ba0c2b13ae820042b8a29010f3e82bec2df6162b049585c6c3c56096f05cc832a42c81275d9eae8a1744ab92b5d8400820ac12d6305c9eaec296c124a0a8504b74957610020cc305628241417d216a3057d85bec2c56092b0b8d878ac133216410b1487d0417521f4904c04a1766d3a08c2982ec7dc42c821ff10fa08d40413021f490ad282a442e81239d994e8f30411860cc30f15824ac2df629011f8e824142d46369d86b18348c753b0c1305fe8790a653b3cc10f1585cac12561f2b0b7d876ec7bd9289d842c87ea43e9228509f8ecf30410561e2b0615824ac12360a5b05b58586c3c321f7106b4826146859291d8f1687d843c0a3cc10415878ac2e560c2b049587cac2bd6091b052d859ec2c3616fb0edd8a4047bda09190f0c830a41ad20bed04be87a64685923ed84958796a7bdb162d0f168230c19860a3d059e85cf416da16a30b0e8358c2b5a0d230464826943ffa1eec9e76c58b4162609930b898564c15e6178b1076c2854182a09a50632856b24edb0d33045985c4c2b260b130af98ad325adb366d04788f9b472db290114b6c5bec62db092b0f158f3027cdb3e791736c57d42d7d366d858a8ecb47982082b0515878ac2e560c2b0b15824ac3e5616ab04d58246c3f360a5b0b9d859ec2bf616eb05b585bec3b761f7114808c6b4735b0ae104084a6b62b4a0a1498d6c20446d5a0b7d1756c5fa4715936ad8f168327416da15ed04b7821e412a216851aa88ce44124938ad8f168330c79a20b7d1d0485cf47d61372d84fd87cac3ed53b2d9e60820ac3c560c2b049585aac13560a5b0b3d82dac2df61f711480855f410220cc3058a82b842e7a08190b5187614685b096f043c82492705b1e3d04428348a605b085915c8480b63e060d229fe6c58b42da221351526877e411220889041882d4c2ea608d30b898224c3d260b1304398262c3ce61f3304f989934119e2b4d1aa688b5413021f411b268a2542b5a161d1bf2828bc10fa21b5049f8ed143bbd2b4d8aea820d42c6a093f1ac48777a6a9b394d116a82602729b162d0fa08d934421a15ad0464882126c9b2d9104004993618b20d490fd44a9361002162d1fe28f3944eaa08cf173a8bdd4681a1f41060089e342b5a2d91108649e362c5a08c30fff823243f520ba90ba287e142c8a0cc10b60827043fa20b530ba987d4c11a61713044982a4c3d260ad30be9821cc2d9608530f3987fcc19161e0b04f98d4043c1208d90bb0877643eda0ced0ffe820541a46168d052682f543f29210d8400878b42c3a0b6d059e89b441002167b0abe8f036520231e10b7d4d0362c5a1e2d137a856b42c3a22d504c08324c15261ed31a8087fc43ee2096b05b587dac1856092b0f95859ec2b7609fb05b68a404167a157c937ac23243f521f450b2285ff43c861f4b046585c4c11260b130f398260419221fd897bac20042c5a2fb51d3a856b411921fa9042c828bc10fa093f11bc8777c2c821dd50fa08a4925ceb0d310ec58c1545aa93a758698858b43c56172b049587cac16d61dbb0fb88a2543fe215ad100485ec25f6b161d1bf288b54145e087d049f8e2d43e8225b51c4a8777a4b6b21b51cdac76ec3e56172b11bc486d610021e2d05b68a204167a16410415878ac1856092b0b3d85bec52020b7c9c5acb45413021ddf064982a4c3da635010ff887dc412d60b6b0fb5830ac1256))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3b15b1830b275b7098b0ad64ab6e15d621a2996dc200410560aeb0b2087704161124db8400830b451921f3b0ee089b427eb70b150b558296c2e760ae10492824143f19235b86988775479da20ab16708c7ac59a60af30b79827cc2e2608930f4982b4c19660c3304d98234c2f62088905dc8fe6a70b7082b0615859ec63822e789fcdc34c4106208910f8885bc419e20af116cd48e6e3f720a790b974b66e3ffe2deb19f58eb4c134a15c915e18fc6c62f2082b0f15830ac12560a5b0f9d85bec52022ceb1735876bc3ade16cf0b428e5ca7e371fff063387c9c1a2616850fdc85d341a620af30b79827cc2e2608930f4982b4c19660c3304d98234c2f6208890418822443e2216f1067882bc42e4e15a71d69827d4134a0c2d0ae485aec57861f2b12b98349a67d71fff0ac78344c6ae52deb846189bac68e60c130ad18790a63d70ccb1b3187a4c180209f3153949bae2c5a08c30b1e878f45b663cb31bd84b3ae19860b1518bc820ac3c56172b0615824ac3e560a5b0b9d87cec2cf616fb0edd8c70460c21d7d05be8b9ac52d72b510616820b414c624d29735c7ee42e9a2caa9335c21e43e4d3a6b8fff8f1ac18ce17d504d34f1ae3ffe1e350fea85cfa48d71fff0493878d42b1d306b8fff879fc3c6a1da697d5c7ffc1a423ced113982bcc13e615f30b8987a4c2b260c5306058262c3c9608d30459887cc61e615e105aa87d5418ca09bc9155c5c4c3bfa3dd29655c30b413ea166e9255c27d4111d38ab86168a2ae13ea1dd69855c775463a520ab8eea8b42a7e5739d105694bcae162a087d058482bac2dd609eb0615858ac16560bbb0b3d8276c3fb62c2a9895c2c543e760cbb055d830ac12560b2b0f6d82f6c2f76157b1615c34545d21342b8419834cc3b920ba89415c7ffc18ce09271de58bf2e66660c2c9be5c5d0442e217529de5c7cec6e960aba99e5c58b4162609930b898564c1a66178b1bf28c72e7b8615ac90e5c5a8c2f7a2bd29765c7a4c3e6536cb8b1682c4c131630f104c04cb2e15520ab89165c870c130215a5040a4d32e2d0a1f269265c3454719716d50b728590261971e2d0ebe855f413da25d29ba5c30ac16561ebb067d855ec5161234b92d885bea7a970a5b0b9d87cec4065254b843e8275272970a6f04fa823445191214b8f328c0b477a20d330f99826942e261e931a4885a2c19963aa104a64912e3e76378a9c25c26043bc21f1304498294a7f170b2b055d8de2e13ea0c2c93c5c58b4731609a51ec58ac2c13013d8b8f328c0b43c520a511e044e62e2c5a39311de88df947b863dc09745c2004162a16410415830ac2d560a5b1cb982b8259170d15053a85b52491709251c45c30ac14b5288b8bfa828da61171e2d0af6827b412c52f0b86a88c7c26e17380b066149c2e2d0a1d6e9d85c5f2416d92b0b84c98f9c42b260c831c284b42e1a620d210adc8f3b444e60af30b79827cc2be61713044987a4c2b260ad3061987fcc11a608b319f985ec270171e5b065d824943cc61fcc9ff9c7c4c2d2608930f4987c2c161626c299f9c22243fa208310f88822442de20cf104c085b0465e521f38b168c0b46fca085911b98260275e70cbb06164abce14a209809979c58b42f520ba9062c87724134a08ed0fca4a3ce2e8a08309879c299416aa3f738660823042f5217450fe84edce124a1e9b0b158596a46e71fa90664856b25ae70c590ee44d5ce2e9a297292b9c356c72e70c0504924a5ce2c1e168504688223c13ea28c89b39c56943c420a149d39c2ff42b912a7395228bec4130122739fd88e68a78e708b911488336268e7162d046187ffc5b660af30b79827cc2e2608930f4985b2c2c960ccb069188acc12792db39cd98299418420c149cd9c58b4118636631cd18324c79da0a930f108272c51660d231159c7db469513cb3857985c4c131616cb1016856b25167162d0461826046ac635a30649856b415261f0316d14ccce13ea15a69199c78b419861ee304ce831f24a671e2d1099831f4133a33a29099cdf4c19853e339368859ea5c670c0105a48e68c68621fa89519c262c2f1617130ac982bcc132609811fd8829946ea60b569019c2494105a3cd306164df4e3dc633a293e9c200c3c853bd39ab1856b257a70cc30b518c9042fc53dd386098bcc25ba71fbf0f1a8e34a4ba70cc3058a8598c3e7931d384328f58466c60c1506418f9c454893ad39e3087e5414ca333d0bf94f34e3cc624d29669ca9145f6239a29269c27d43f1938d38fff825fc7ec60d130f5d8dac462a537539522830524ea71f99054c4ed4e3baa0c6519a9c302c2d160c4b046a8227419061e4c9ca9c775411a929538efe8790a62a70cc3058685c3410592e538fff878d4146a1fde9d29c34c411860ad30b6585f2c2f620d230f8182934197a08130b714814e3d661f4b0ef4825142c8527938f1985ecc16520a9899c9c34c411861e0d06868225c17ae0b950bf98b24c3fe5219386988230c3ef208f90ef38313c19ae15e90f59826cc59271713044982c4c2de639a29449c58b4118615dd05ee8333c2c5e1f99064c8ac4e7c421ee89989c5c5c7a2523138f22877a27a2724131609828fc3baa0c651b098f9c46f6209810ad282f926c27162d0461878743e0608d506918c4a414152c13851f877545bc52413869883514168a0a4505dc85d5c3bd21eb30b898254c15a617d30b28878242f612de38b168775c6b4635630ad682694169e1fcf0fcc88b8c2e263ae38bf98222c65c7168d0fca48b8e2c660bb305a582ca4153216bd05414a38e3ffe08ff1830833fa7ec71fff0b3f8c18412fd27638ba6830b276c71fff15b1c27d42b7d33639d518be8a46c7090304b14f58e3c860c131f314d58e1316178b0b898564c15e609931cd14f98e11862be116544d98e3e960ccb0b8987a4c162609f31cd14f18e12560b3a9631c28ac3c56162b04958566c69820cb9041c85fc25f47162d1eb08cb44734609a516e04ce8e3eea08f504fa834d25b4709cb06914d68e7ce237b11cd1c2604548a29ac98d1c7d843c31) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b0bdd855ec7e9e3b4f0624829243c921ef70afb87eb414da0d57126785b74766e0b7d0f5b82adc7f8e25d3043c828e2499f1d790f5b85d442d060cb89067c2c5473593f4f8400878b4194a0aa50b6a4ed3e1002294f0b204cd3e7342383091a7c58b47b8617a90ad6834a4729f2b3704c04a53e481e0c2698a7c58b415e615f30b898564c1626098b04598870c6f2d224f8bd485b043fa2344f8f848f63a489f1e911dc24e13e1a622d8f069987ccc2e261e93058982b4c11a609811253898447b1f08890bd84b63e1a62162d1ee185ea42b5a0d290b3285c746fca0981040a82c4c19260c95054a85c4c15263ff30f5987b4c15660c510f3485ec45e1f17f904f44dc3e1316178b0b898564c1a66099310e18260416921fa89287c58b41a420a15060a826946d961713069985ea43e3a09c11de94c83e3f823c569107c5fd451553c0f8f3f8769c7cb20bd69207c7ffc10ae3e5904b34c03e19861f3b045d82aec2d760c2b0b1582cac3e56096b067d821ec2af60d5b0fb885a8c59ce0a0512d04fbde145a2ef784c687dc26def0d310b1687ffc4c6e20770f2785cdc150e08cf069385b3c139e0d4f0ec487d641a261dd51e7688e5c15e609f30af985c4c3d2615930b198302c131608d30459887cc522e20ab0f8487f441062085105048202413020d4105d485ca43e3a3077868e8235240ef1fff062c8f15c3c8e0b170b3b8267c117e1e3f0af7824fc167e09a70b9f876243eb20d13121b87714158a335706618ecdc155e0a050b0288b9c12d61f6b061587cac3f76167b04fd8b39c2d4615e31c634ecde6c2e08c2959bc58b4162609931f3885c4c2b260d330bc58f70c2f5221378b8e856b27c6f0d6105a48fdc43f512637911b8316478ae3a6b049f488de3ffe08cf0693878d42d9d243786988230c3ffe37d70f2785cdc150e2d969bebc7ffc18b23c570f2382c5c2cee099f045f878fc2bde093f059f8269c2e7e36d715738575a6daf0a6f188b8cd5c61ae17cf05428249414b60c2b050d82c6c12d23ba6986bca29c67962aa7172b828fc642e09f50fa08f55a66af1ff10fd88809a7aaf340916abc30b4145a0b4d0661826343d1a22e71b9685a8a5caf0d311eb08929c43ce214b0bd88eb9c70953c578b168775479da23970579857cc2e26159304c5822cc6f2f3dc30bd487ea42b5a0b4914e048e5e768a2a709ecbc5a0c61852d9784678349c2d9e09cf06a78775479da29171055889cc63d62deb059887c242de609f30af98224c3d2615930ff98322c11a608b30fe8820c410a209810ad2835043c821fa90fca87d142d1a39178ed18790a522f32e70bab4c45e11860a6f0bdc82abc6c2f3a0505618c99a742f20490b1e8b6f2642f162d04c0856941ac20b490fd4834cc16661f33045985c4c11261e930ac987dcc17260ccb0af985d0445961f11064887d9471ce0b1d11b04879e1a623d6113c58db9e494e17b11d73c22246c212ae78bfa8ec6265cf17f51f2c48b9e3c7e15ef0fb84b39e638234e78f1682c54578138e786988a29c67962aa70bd887c243fa2085104c0856941ac20b490fd4834cc166621a90b898224c3be61ff306458352c122a168d0401858f42f2932678b1689934740a0d330f99886a4102617130f4985ff413160ccb0ad687c0c2c853ba785428249413320ca9197d4f69e2afa0c9d05be4d69e124a0a5b0b2d830ac2c56096b0efd87dc42b1a09629353c7b4c4c862aa7856987b4c2e260a9306998762c43e524a78f84831443fa128a785a98234c2e261e9305898262c3e6621f29d93c34f461160b7c9993c204413e20d389e93c2aa419712d27840082f043b820cb89c93c2c5413561fbb0b3d820442afa1f610f9e4989e3baa3ced113982bcc2be617130ac98262c116621f30bb782a14165d202791a38d71a7f8f1e2d066182c547e4127c79d6382002778f1fff14808344c2df60c6718b6828da6b8f32c71363834242d0a1f271e6085fd4105636b1061649b1e2e9a2ac69d63c22842c812ac797858dcc2658f3cc70b428235a798f08d70ba68e31c11a231f09c63c330c162a3d4a9863c7f14184a16c50ba68cd1c10f208d114f88e2aa668f3a29046b48d1e3ffe16d111ad8c7ec75f61eb90fe285b146c0e0b3f04d385cfc2e9a2a469d23c224c2ea52a4784008921c3e82172105e08770465b61f0f0584830ac2dd61eeb04d5858ac12560811044d8766c3cc20a6f069885ee4155e0cd90b5c85c0c7ce2098106488a2f43b260b930b898224c15a617530bd882224106124879bbd82004162a08ab0b55826ac12361f9b0b3d8204415c2164105d0878ac2e560c69053c824ac3e561d7d05be85bec3b762eac9b03c7ffc119a32071f5d827fa640f2c071dfd8936a780f0c2b04554b01e10020b150ee085f04161216eb04f5858ac165609db0fed8ab4277f70801058a8590414561e2b0b15824ac2dd617db0aed88f6a63f71fff14808344c13fe173f0466894ea75f72c3b0ba688bea65f72c69040048bee49f61ec50fac85d646af524fb98dd8faec41f528fb848a85e5261f72b0b0b16483ee7af609a713bd8ddee185632da93bdc26ac3e76081104168e52c7eb53d7b93dd8c5ec6af7297b0615822ac2f41297b956d87c9a62f724db133d820b45cf71f3b06158b2ea4cf70b1513ed8330c162a16ab04d58296c2cf60811049282b8410321e63129d855f42f7a16a293ddcef2c185a23bb04164ceee3b76383091ddc330c162a2cbb06158296c2e763cd304924c6ee2d0a2ebb1f5dc92ec167d2ebb939d829ba6d770b1504dd856ec2c56092b0bed8576c55a12cbb840082c54467524bb8f168330c3fba083d18e0827542cf60c2b05ed49cee10020b151a9d830ac4677082b0f6d82f6c6475353b8f9d8b2aa4a770801058a82bec2df61efb0b15824ac165617db0f158776c64771641068a85f042da92c3b8fff827fc18ce173f04668a76c4e160b15126d8f76c4fb70c2b057587b6c17b623db964582c227bb709ab0f9d82044105a09f51fad4a76e3ffe1ec50eb78ab6c1856) (ReplayFast.packedGroup 6 0x70e10fb4823a42ed21e690bca82c64f1c217b1044498e02f1c308c30f848331413462070b870c34c43ffe5b612b1082d8419d217b10f8494d843fa21ebd040483024aac15b618461878f41a4608031a5454d861a6208c30f84832143fa20cc5040485d8caac30c990b94595861a62162d3be09e1842f12084904db855dc16020aad0fd4834cc16661f33045985c4c11261e930ac982b4c3ee609b30469857ccc8c217b1125387d94182a0815064a82a543dd1646185b085fe415d178618698858b4118666213dd092e841ac20b490fd482ccc112609b30f7482ba413ba1f79135f5ee8611860923043f89afa97430d3104619ca843ef20a1f0f9882ac4629e250f375082054134a0c95054a98484980217130bd482c4c15a6098b04c0834a447016ea1ab5085ea47b864a20ab50c34cc1666171304498db2c1366163d14a05ca862c5a08c3135f827741a5a1ec33450928842f520d330b8982c4c15a66ec104c05a286c2421713058982b4c13026d210ba98234c19a608930f498564c13660d4b0f99827cc1596264d060a82054152a09e90401825143c856d2186988e5e42f620b610bfc8222413d21fd104d985b0411260b330bd4584862ca60b530f5982bcc182a0815054a95886d48209e8b310c34c42c5a08c3047c82f744d7d4a218698858b411861f1d04e08dc3c130215ad14c082c4c3e260c9304ee82f742e260893054982d4c3d6608f30f6987d94494e17b105b08bc3aef83162d046187ab43efa08fd0eff9ab04c78217130fa58290ac7830b1304c09cb042f52264d1816858a4175e0d2f05b785ee410fa0a8505cc82c6c18560a5b0fdd859ec61960924b760c34c43d8209c10bd487ccc3d2608d31cbc92d02d5830b490fd49cb064cc21f32a960c58b4118643410b5687ab43efa08fd06118288c18ae1f3f0eea9430464e22e33107882bcaa1830d3129a08305415e609f30af985c4c3d261593058982b4c11a608b3112782602968317b1044487f42a6830a6531a0cd98c148543418b169cc04a8826241069982ccc3e6608b30b898224c3d26159305898794c136608d30af9949043baa2397050a8c9c42f120849352085ba43d2a0ae8b520c79142bf217f9183f5490614ee4880b120c58b42f521fa913268f70c3f120b493ac0551061a62162d059285c943e4a1f6f05cf87a7c102a1dd5057985bcc13e61713044987a4c15a60c0b0ff98234c870217b105b0822242b2a63818b78820c287030d310f8487f4410120a0905aa5d6062c5a08c324408775478ae2a3304ee857743bba0bdd0b1187b0ce90209c104c082c4c1926171305498594c16a61eb305798222c3da60a152e4082d84489e3780ae40d820413d217f90b465d206182a0af30b8982c4c18160981066085d52910309ef069f858fc40ed60818b168230c3e3a09c104c08dc3c162615ad0b89827743bba0d3f0bf987754172973018698858b4150216810508858442b2e0d170be88775416a608d30b8987a4c13161f3304f985ea47b860c150f8e856b2bc030d310fff89afc10c20a610ed887fec1a0e1f8704e3828041202173106588dafc1a423bbf28005b00610ca0c14a600c2ccc3e6608930f498794c136608d304f4879142bf2307ea800c8dfc47fe098b0ac585c4c1126165305a9834cc1aa63b7e91ffc58b42b5a3cff0b16881fc2e3a17a91d9b834cc16661f330b898224c3d2609530f298234c56fd3cff8fa58232c19960acb0b898224c3d26159304a98794c3e660cd31dbfc993456ff1e510f4885f4246ff162d1eb08f6fc2b5a1665064182054182a0c95103f8232c19960acb044987a4c2b261e5304d987ccc19a609e913268791460ff1e910418481fe41be16430b658304c2e26231e9ddfc58f42e923dc313e887ba27b7f098b0ec585c4c15261eb30fa58272c63421ff90f1e827a26d7f32e70b0349afe2c5a320f18a78957c673e0c010ad2824841ac20b49040a87ea41a660b330f9985c4c11261e93056982ecc3ee61df30b6585f2c17261ff306458212c1a9608d3066585d04447e2cdf126f85fd417ad223f8698858b411861f1106488af7c3c1a0d0d04e185e542c7a15ad040182c7414852bdf8698858b41186091517af85ec43eca1f090f8e82474163a1fd104048282418120a991fb8825143ff216e306914b37e2c5a279f126fc24545ebe28df8fb28c37e163a20df8461892c42c852f5f8698858b4118616650ad6858f43dda17950b788d57e3b46168c92afc262c3b16370f0b8982a4c14420d330f598252c3e960ab313268f70c2f52302d04e0879a4102a0c15064a82a5413d209450ffc89f4a4f3f1fff05bb87e7c781d339f84008230c3ffe221f054b82ddc3f3e1e7f04e18769c2c7e32e705eb83484663e231f0b8982c4c13021f4106a68cac2493f0d4d061687cec15760c2b059587aec19f6157b19a74ec7e14a21e6505da4cc7e13ea0cbe918fc58b41a66094b0fa5899347b8617a90ad685c747c3f080305214b87e61f631a10b1e87fe43bfa0c130fd14887e3f82281f103b4b07e2c5a08151c98859946395281f91a7834cc16661f330b898224c3d260b1305698352c11a609810fa08a5bc441e2eef04fa8c7be12ee0bef055f89bba5ddf09f50ecf4dbbe2fea09669377c34c472f217b10478822243fa208310f6082244102a09a51fb7883be13ea1f169fb7c2c54468e1f7104b5830ac2e761f3b06a6827d4105a1f8d0f518200c4351296f8698858b4745e39790bd8823c411121fd1041887e443d8217110448820543d4a09a50ad6858744a5e3faf8400878b41a9a0c2d0f9d822ec157616bb0615858ac16561f2b04b5824ec3d760cfb0f1d855ec1ab6332f13978f2bc194a16a50eba4f2be6a5e2caf8400878b43ffe0b110bcb8215c3e2e16b505b6857b47061272f8f978e5a4565f17b90fd74ccbe19860b0d0f86832d4157d352f91a387dc24a5f1e2706a6830b411760abb0b1582cac3d561dab10674e8be10021e2d0fff83534185a1f3b045d832ec15760c2b0b15824ac1656082b04cd82f6c3d36)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162d06a087b24d25315ad04c58762c2e260a9305a987b4c75ce6e29841887c242f6176298b168264c79da15930fce8297470a16a2984ae928a618b24610b914c7aa42eba1d7d045e93c24185609ab0475857ac10360a690fe082524145261c93fe496f24df9209013de49f522ff930a47054f94e22df935bc92be48251cfb9157c986988318493927bc985dc8775ab793162d059285c943e4a1e9f0eea885042fc97dc9bae482ee4106e79c905135d7268b921e6116319dc228b93289326845e726ae1231790f308b18a939361c90b8b907243bad61c9bf6482cda83935ac905a75fb262c5a1f8904248589c3e6e08110fcc8798456261f18ad64c28fc3baa1fcf216487984102215a6a164c34c411861f9904f09dd2411260d530ba9878cc2f661e51059487c643fa208f90f22877a43d6617130569832fc2f61774986988230c3e2616d304d987fcc13021ee90ad2823e43f2a1e0d0bd85f52610020d31068082c043e821641163187984949208c12d249e92413de163f0be78575c2dc21f990bd882b4c2e260b530f5988c4c3fa17a498f7087f3ab493178f0f708353a949328930eeb82d3c2c5a528932248224c2da6158b11c082cb4f09164498fe787e64ff1178498b1685b4c2b1634810ad68775414ca09a514785fe262ea617b3050582a642d8209c10fe8879143bd21eb30b8982b4c72a63480a9c4c275c129e1ea7043b82f7c2dde1e170b6f82f3c62f20bb90fcc8b18c3cc24c890f7094a2445020ad30b698274c2e2608930f4982d4c3d6617b30b598af0c15321e450b6087f42a51339790f848214416a61e090b8985f4a9913660904f088a0415a616d304e985c4c11261e9305a987acc1aa616b315e1879443c8a1fd0a784c20acee1331790ad355c26128e4d0906a282914861265090ef4826cc112627930fe750c2611860c2305118315c48254d09aa84998243d9d5509b304994262c5a0c4f0ba785e3c66260a5d0ad68562c3b1608930549878cc2f660ab30594859a42d3166098edf834c42c5a4c090f58826c43c2e16e70fcc89e4c66260a5d04498f38298131edf0b169802414ba15ad0ac58224c3c6617b3059489d4c3f9d6009b7f88b04c13de1dd510c95bfc62c7e1dd519c95dfc67b4e1e2cabf8c330cfbe21fbb061587aec19f60bfb0b5187a14169a15bd1fdc5f7c63c5a0b152c788d39a9be31e2d058a9ddc4185a0a2d3ad882d341a9a34c104c68563417e20cfb057d87bec12560c2b0b1582cac3c560cdb061d82cec2b76091b052d87eec2cf60a7b0f0d834d4124a0a8506b4923c469ce0c7d0ed6963c6193a1f3d05be523c63c5a3a0905b68560cdee217750f728d9c2dee30801066885902eee30cc30f9d822ec19760abb0b5d830ac2c56092b059587cac10561f1b04cd820ec12761ebb067d87aac19d61deb0f4d821ec3bf60c1b0abd8356cace21e05049287a142d46158d18a4559c68ce20cd11a04519c63c5a747105b6949c4601e0cd92138549c62b1a0d051d93509c6198616a316738778c130608b8ba38c78b4162a1dad0ac191ec419720ab9066c82b14601e158d35d88c18414d23179041c9dec619c217f0abd8c35343b7a32c2a3d8c78b43d3a1d9d0ebe5aec6140a300f04008590410521ee50bba834d417220903069c5d6c619860c2d051682d34518179b18400834441622158104388309c122e77310b16877d48562161d04728560c2b5a17750b1e824ec3bd20c2b04fc857e4b16209e6a158cecdc41be09e70b81902c4158a58b1061582fac13363d26ac58c78b42bd6169b061c858e4143a0828a058c2c54f2a20c2b3798c5aac135639acbb98c58b41a323e370f3485e142ff21ff91ddf8e94c2b59533186989f0c4cc6217b11cbc8e53ada631e2d0661825ac14360b1b0f8d8266c3d760cfb0fb8825a42b32173905b687ef419b216a305028780c1a7a35a6b318c58b415a61ed30b8982a4c1a660c930ec585ea47b866610be18c34c42c5a08c30598823c416c217f9044487f4410621f910b88822442de24f913b28834cc166617330b898224c15260b130569832cc1766098b062585b2c13660bcb0eb9826043e826ec10b6082304d2a21de904f4825242e921e690ad683464157a0a990b0e822742e0a0c45044285c0c1a461ea30fd1857f4aea25cd118e0855bc2b5e167b0bdc830acf2a15cd1a9a8831bc195e1edf0bdc827d4f2a22d430615824943f76167b1c638c32c2e9a0b4d063e87dc414f6162b06b555d4610020d110af38279c2f7279510f1c830ac2d3553518efa8aac46482174d05a6830ac3ee21f3b0b3d8ffc4145945518b1587a6af2a30beb04cd8cb2ad2a3162d0461878f42c7a0d230ad6832f4113a0b63067183312eca3162d046185ea42d820981058987c4c1926169319e585c4c11260a930f4987acc1aa61e330f8582acc13960b0b0f2885ca43cd2093506b285c7413d21db50f1e831341a454f91b3c885ea42d82394eb3c8c7ffc1a660b330b9985c4c11260a930ef985dcc3fe61e0b048a82f54172a163d3c88556461a621fff042a9724496220d33059985ccc2e260893054982c4c15a61df304d985dcc3fe61e0b04c08245417aa39790bd882d842ff279110b1e85d243bd15c918fff8358416921fa9069982ccc2e661713044982a4c15a61df30ff98322c3c16091505ea8eb9c9e230d310bd887c2410620b410eca856543c7a168ca588c34c42c5a17a91ee18acdc13020d290b608e5e42b5a1fd10ec58222444617911869882d84111208310b78876942b2961118b1682d4c11a617130f4982c4c13161f331bcb59846538215aca308c5794f4230d310b1694b0410aa4fe1054085a04142216110f58826c42b2e0c570be882d4c11a60cd30b8987a4c2b26098b0f9982b2c2f523dc30ad685c7440fd4fe18698858b4cac20b250b9287c94135a1f6f05cf8597c3ebe1e010b8085cb4195a0815057985bcc3de609f30af985c4c11260a930f498564c15a61633065982ecc3c9616cb0f29826cc3fe60d4b0eb98234c199608b30bd487ea44c9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c450f1a8329c174e08670b3382c9c3e4e1f29054282ae41336159b0615858ac2d5608eb0515835ac15f653050fb85b1163ffe4b84a622c231c132e08f7052f85e9c145e638504b75a1163ffe57850ae28a4041a260afb0497875bc2c561f290acd82ae2af0b1fff26c28571cf70b08570afb85d7c970b0c670497875bcc70b1f29054282ae42b362e2118bc5361610020b7d0b3d879ec12f6157b0ebd830ac2c56092b059587cac1056096b04cd824ec19f61eab06758306c12b60abb05d589cbc62a65f05284296214990a57050b3082044100d4c858f168330c13fa0b2f0bb782a14117158858400878b418920a4905345421610021e2d0b528bbbc2ee95f05840082c443e2e770584fa85dd2ae0b08010fb885904a60a156f0f17832a4150a0ab8a982c330c162a16a30ac6834142fe2317906705d4161a6208c30fff87de411f21d870bf3876dc11de081f068f85c7c114e09ef0f1a8344c3baa762904c085694e40a5a058bce9a81616fa4a059a91859eae40b0a151b3185bcc11260b9304d98352c2e820ae9064887d144fa544058698858b4118647d93dfc87de411f20a1f0b8f827bc2bd21dd50f598864c2e260a5d0fce8eb6af7f3162d0461970e4ddf21ddd05ee8588c1a7e1dd53f7c87acc136615b30ed985c4c11261e930ac982c4c15a6175305458202c9e220980bf7cc57a42c8a1ee8b77cc34c42c5a08c3271c85694c37242f90f06834342afe6ff10bca82974a13142f9846187ffc9cf25e790bbe85f1c2cae17f7044f8337c16fe1dff0b6182ffc15fe0a670f9f8344c3c6a1dd53ebc955e416a61753066985c4c112615930659826cc15962bc304a2948e2faf31f09046285d14a4722a613ba4555e61a6208310648876fc175e0a791d7185c4c15a617b10ff8994e416dd5e798b1688284e8f14e7986988262c3b161713054987acc2fe6088b0f6982acc17e617b115e187fc43e1252b90ffc8cb8ae8f31fff21dc85c4c3b260b530f5982bcc2e820a150648857543baa0aaf0f23822fc127e15ef0f1f82c5c2cee099f0b9f829e41a2633573c5c87914724543b9869882c4c15a60cb30ef985ec43fe21f09295c8e68cce5216f3048a8224c3fe61d94b0dcc34c42c5a08ad0fce9bfc4e27217130569832cc3be616cb0bd887fc43e1248b9295cc7754122a78b90ba98224c13661ff306458af0c2f2a44b98ffc85a32f1730831064888e6cae7148b984619eda46cc616f3106f8224c3e0609b3069187fe4578557398fff857543baa1e47045f824fc2bde1e3f058b82cfc134e167704cf85cfc147e0a6f0689994e613ea4df10fb8964e616d669398495878ac62f171398b1682bcc3e960815058e8814cdc731f450b21538e613020b13064985c4c1526165305a987acc15666a4115e1548e62c5a08c30fbe823f418855c398b168230c2ff27fd90ef4857a43f320bdd0f34832cc15661713054982d4c192667d8bfecc7acc13661713044982c4c2ea667d99d73826028fb30d310b168230c129267990f98822c42ff20889312c947643bba0d2d069f97e643baa17130589826042b4a3ae73e4c87652a3b3162d046187ffc8ab21f7d047e82cb417fe0aff053387cfcbf320d130f1a877542e2663410589832cc1766179d04c0856941a820ac91d7382ebc2ea608d30669829e411261e930ac982f4c13661ff304f982b2c3de21d950bf28310c191a1e5504aa876fc188a1f4504f4827d43cd20a2d054c832ec2c52092b060d829a28ab30d310b16994a413020b130f898324c2e260893054982d4c3e961dcb2fcc85d2c13960831052e82bb42de23e711a548b87c150562598b1687cb4115a092d0fce97e642e260b130b65826042b4a3ae704698334c3d26159304f982b2c61be0814afccc2d4c10663ae70418822442b916799b2f4834c4118659990fbc823e4143e171f04f787754ec52098106a087b245302098b0b8982d4c3d665168acccc58b411865c990eee8588c3d860d3f0eea99a642e2617f3044585a3417296699869882c4c15a609810bd8856941a821f090eca820c4f9333a470ff9572661a62162d0461902643c1a0d0d0abf858fcdfe21dd5052e82e54a13315ad191885fca81330d310b168230c3ffe77e90bbe87df411fa17c70b2b85fdc113e0cdf05bf877fc2d860bff057f8299c3e7e0d130f1a87754c682179d270c85c4c16260ad304c085ec42b4a0d410f84820c486521752a70cc34c416a61eb30fa58310c188a09450fa28231413d208310fe88350413021f1306498224c15261dbf0f6982acc2f621e690ff8820244f260b6f045e827d43f721d7d26f88a1842cf577e98698858b4ca52098105898324c1326171305498564c2ca60b530f6985e2c2f6215ad0f8485b2460fd65e98b1687cb4115a092d39b4827bc2c7e61690fce9eda499d209810ad283504102a0b1d3e7485c4c15a616cb1a408837c3e120acb04188564c19a57ce985a987d2c71620830a674c58b411860b1306498f9c42e260a930f8182c742ca60b5304198772c13960815069185694112a6a4106098e9cc3f457b698b168e68c182a0b1d1f385cda61a6208c30eea969a43ef208f90fce9d8a4734609810b79827cc1a8208930f49826cc11a651699479827a2c2d30d310579827cc2e261e93058982b4c11a609810bd88350477095a69869887e74ec526ff11cd18260415e609f306a085c4c3d260ad304699b8a2c8d308c30fff85a3c110e0b8f06738263c2b1e090f0547891ac3e1e0c8f04078783c11ce1e8f0ec78344c3baa762904c0835842b4a71a90fce8319463d639a313758f18415e617130b658837c3e060d2304d18e45ae3530d310b168230c198665293b9499ca4147a1e3d0b1e89bac2b5a179d04c58762c16fa17130549859ec3cf61d930f698272c1856162b0ba085ec41a46096b067d877ec19221ff106b185a8c141e088f0fb8856341a0a2362bb94c7c446f963ae6b394c58b4da5215ad052e8c7ac73463d630b79877f4865308930ff98322c65c56d2984c58888c2e261ff91d71594a61a62) (ReplayFast.packedGroup 6 0xa230ee385f1c2cae17f7044f8337c16fe1dff05968770c17fe0aff05338344c3b121f590f1a9bbd4107e53f58efa9a7d2c7eb082b0f158a2a41856092b052d87cec2cf616fb061682df456a21d7cb4fac8de4105628a928fac30ac2e9a1f3b06165fbd62c42082104c05bbd62bca46f50b1b85a8412ba1d8ea37ac5b44177250f50eea9b3d43e7d72f598bc878ac2e56092b0f95973d62df633bab67ac25743b1e3bcb06a68de2c3b7d44f584ae8763c3f720b6eb47acd13c1a6148f58abc8e16c62f150f584ae8763cc86a6eb505d7829e4940a6a050ebe828f4117a757506008788462f21e2b0b95824ac3e5616fb0edd986d4706272d4babac7f04c4ea0b530b8982c4c1816098118bc820ac3c56172b0615824ac3e561f3b0b7d876ec706222450f9f834bcb3aa0a650f70830b4109a08d4b13ac20043fa21f9129da826043e820b6f0b20828ac3c560d2b0b95858ac12560b2b0f958236c1a760a7b05b585bec14761dbb1c18889146ce2233319d185d343ee259d526f854ed61a620c93054987b4c62f21e2b0b95824ac3e5616fb0edd8e0c4c36a1ecf396a9d75472f22cb0b0dac330c4646173d0ef185a8add6b58352b5a87f04da6956b58400834c416a61753066985c4c1126159305b782c4c15a60bb30f3982b2c3f7209810621928143e820c4504a287d143afa0bd90eec822f4112209490bd88590410561e2b0b95830ac12561f2b040d85bec3b760a6911228e0c42c520d2f126287cfada6b1fd10edf930d42e261f4b25ea8310c16d20c450fa29f8d4e5aa61359de5827d45d017e3593088e5e4fbaa1ec1046085b042da60893250285ecc14161e8b0ebe87934117a08d5054c87cfc10fa0d2ea61ac2c4c15a67dd504c0590d61a621f0904449ef52b06b1e2106489df542ea60cd304498564c3ce60acb05ec82514188577d58698820c475ce1f093deac23142f623f2b291c52f56106616730fa582724b24a0c42beeac34c472f20831044885ec2ebab0b1334ea85c4c128a1f4b291c5675613ea1dbeb4eac2c4c192617130549820cc3d660ab30ae48af0addab08c31d4e8348c516617fd1a5451b563c5a0cc30f7e9dc14177d4ad5af828265ae5ab162d046187ffcf3ca55550aee877742c461e230b6387bfc2bfe1f7f0fd3834fc199e0d130f1a87d643baa4f552a0a9a8a43d1d4f55869882d841ac20981058987c4c19261713044982a4c16a60a0b0f6985ec43e121fd10504820243ea955558698858b411861fff2f4a85df418460a230be38595c2fee089f066f82dfc3bfe0b2d045685b0c17fe0aff053387cfc3d9e0d130f1a87d643baa4c250bce825748bca506505b08358413020b130f898324c13261713044982a4c2b260b530f5987d2c3da60ab30bc5948e42f620c4504a287d14118a1ff10fe887e4410120b6f0fdc9a494940a0a3d0ebe822f44f261e69069785ba43e520bbd05428252414d229d1369857a563ffe53150aea877543c8e08bf049f827bc2c7e0d4f04d385cfc3eb20d13238a93254a82a4a2922f2532562c5a1695054a8358413020b130f898324c7ce21713044982a4c15e61f4b0ee5823cc13960815170f82c743ec9471584ae9eb948bca50650bc5835847481531586989385412ba7ae516709179413161d8b0bc596b942e260a930ac99af9416a61ed304c98260412c20d610f208313cdc514e158fff8d58cc82a1d87040f8347c3e3e08a70627827bc3c6a0d130fac9d8a413020d612a0a928a43c1d54158f5496b92c82b0d3131f287aa459c25ae535f291f9415e609f30b8987a4c16260ad304698260475ce1e41371451f962c5a0a153db48c622d7cb163f0ba79d8a41ac20980b1f2c34c4118645e51b7b824341a1a16b10be18beac2c7d45e59670991a2f3cb0d310b16828442c221597062b8345c2fa21dd505a98234c2e261e9304c5827cc41da7ae59850858b2b5cb1fff28328793c2e6e0a870fa78233c149e16cf04e782b9c159e22370f678313c199e174f06938353c1a261dd53b14826042b4a64653b9495d943f72084eabb2c34c4940a4965050a8d98c5bd60af30b7985c4c11260ad305c987fcc191617b10ba087e543fe20c91064682d3cd8ca168ca4b2c34c42c5a179d052e87e7416fa15ad051e8262c3b16171305498764c2fe61ed30ba087e542f620c91064687fc4169e3ae33632c7e3c13ea1ea31807828b2c8cb0d310b16835048d4a3673052e87e74d25150658b168230c880a09dd051e878f42c7a4f250fff936942f8e16570bfb8337c17fe0aff053387cfc1a261e350eea9681498494da58fff9bc94fd4a1d870bf3876dc11de081f0b0f8347c3e3e08a70f1a97492fd4b40a50ad291a946ce61f9d26528769cca5146a586988230c2de609f3044987a4c3fe608d31d73985a43c1a0d0d0aca532963ffe179d0fce994a42e8e0a9705bb87e7c2f7e1e7f18358344cd40940a58b1682604a24a2dc0b792c7ffcce494f258fff9d4149a4a67258aea877543c8e08bf049f82c5c167e09a70b3b8267c2e7e5d2586898fa8cd4094d25a21282604132615930bc59a494cc49592584a287762d24b162d3092856b4a24b1f9d3e12584963ffe17c70b2b85fdc19be0bff057f8344cf449662585339d8a4134d7a258b1687ffcf84a179d0fce856b417fe1e3535025f096984a76290b1f8a2ca984b162d046187df411fa6340a212c5694ee520d310b168230cb78a79c50f06834342b2a17f30ff985c4c1126098b0b79856b43f3a3672ade2c58b411861fff0fbe823f42f8e16570bfb8337c17fe0aff053398d041a261e352d025e7162c5a08c3376285c4c131616cb0ad68348c3f3a1f031ad15bb161a62162d04618764c16a60af30bf98222c2e8236730bf285c441922179d0fce87e942d1a15ad0aca8562c3b1608930549878cc2f661fcb0f6982fcc139617b1048a8348c3fe21f090f2a825542caa0d6306428204c2dc61fd10b8187e4447360b2913a987ffc988a684534a2915143c6a7b84a2a2c309c3c4e16a728a25a5163ffe08070f1a8571aa28b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ad316e9ad74185a7add25b687f3c514e085914288df94554e0b3318f78224c1a956b3d8b168230c16260c9304c98f9c42e260a930ac9820cc1a661f4b04e585e2c811a15ad0f21924f63e06171d069185ea417520bfd16b9578f69c7a635d306e538f61a6245dd27ee98b74d6ba082d06469eb7416d24b6d0fe78a29c10b2605d39ce828f4554e098110f9855f4d1ea3ae70699822f43fa217b10b898302410120cb305d99bf762cd20c98a7eed44745f9657dd8f168330c3e7608bb0615858ac14361ebb067d8346ccaba09ed0abe821f42f7a0d690b5182414741145dd8f1683004adba6edd0593821f42afa09ed1961830ac3e762fcab76edad74f5ba4b6d0fe755b7610b25add39ce8aa9af5bb4a2905a756b7610b26ec1142882052e5bb755d35ae8223ac5bb1e2d066187cec11760c2b0b15825ac3d760cfb32ae877ec13da157d0bde85a8ca4e2735cb06ec58b41316158b0ec585c4c11260a93057987d2c11e609cb2daeca37c10296b5d84fa92d765cf60c2cb9aec7dc43fe2352eb1aec262c9c1a17130f6082bcc10294d5dbcae9d5767796586d17e5595763c5a57b105b65e576aa3a0b7d0ebe9a074147a08bd043e85ef4ed3a465d332e830ac3e7624ab0616599763d76429ca32ed28a42f1e0859145396674d8ba739d302e8aa9cd1ea669d04185b1761316158b0bc585c4c11261593069982bcc11e609931bf287d944595605db9ce887cc554e0981069982cccd1ea15a50b898224c10621df30ff98790451f5739d8b1682c4c192617130549834cc3e9609cb1bf287ea4811a15ad05768790ab33b302d0f14834cc2e260ad3065982eccd1ea16690fe8823041131769db88e82574f939669d8698832342de2082d0bd887cec3fe20c2b141090a7619f63830be4ec203c181e1f990fce9eb941316158b0ec585e2c9c1a1713044982a4c2b260b530f5985fcc111617b3055982fcc13260915318e8260475ce0d6132949347489722bc2b18ede4b42d8208c12f1685e1415314d1d8ad2835842f29551d858a859ec1856082b0f6d82f6c1a2a611cb88ec2574124d511da5148349ac23b38cb04005047610020d31046182c543c1a090d0686822c42d6209c30be18769cbf5a085506a6921b4b0da0c8f3d7682da4efda681d0b3d830ac10561edb05ed8932ad03b1e2d066182df43afa173d059e85ef43b7a6fed8b5188d2c16d977eda8f696bb496da082f14538c0b410b21e29069985c4c19660bb30b34917b4117a1f19044c8211411821fd0a2f6c78b42afa09ed1961830ac48960cbea8f6c2c542cf6097b0615824ac3db60bdb0655834542daa16e505d05ebb69452174ead76c2da4bcda4b6d04178a29c10b240ed045e9c3b42e260c5304a9832cc17661de10b3483264108a1e510fe85c3b63f260d330bf9965b281db1e2d058a855f413da173d1961830ac2e761f3b0616820b413ea796ca5b6c78b4162a087d0abe8c4ac13da173d0616820b4658609f5061585cecf2db39270fc6565b62c5a37e5042c856b43f5216ed0476833247e855e6d8b1687ffc1316158b0bc58d58c2e2608930ac9834cc15e617f30525823cc132622cb04c087d943bca092d0f8e824f4175209410bca561b6940a3ea32036521b62f3a095d06479281480db6a053396875f2bf5b163f0eea9d8a4ad5a5e9504c082da42b4a4dad0bce82574f5ca0c8f04c59a8142e260a3d0bf9826529b5b162d0fff8c7ac59a616f304f98224c3d261ff30b258234c2b2a09950f20824f410621f6d04628790aad5b162d05329c2b463d62cd317d582bcc13e60c8f0b8987a4c940a0c0b04c58234c4e820d5505aa82694118215ad0fe887874716170ad8bce82574f5ca0c8f0ac59281411261d7d0505822f41aa9672d866183534779617bd18bc820b43c560a631d3e58cb63f62174d0b428e31c18561f5b041d824ec18f6367112995e4b613161d8b0b8982a4c16a61ed3347a9f752825b17bf1ae19eb92bc5b588d0fe091634899a172118bc9a814940a082b0515878ac2e560a3d0ebe830ac2c56092b0f95822f413560a5b0b9d87cec18b60a7b05b585bec3b763831112288cccb39a1f7f0fa387a5c2f7e09af05179eb9417720a5d0f7a986d42b16555527068233c11260c01042885b0411821f991e5185ecc110a0a98ace6c330c162a61cd0fd88a5aaa39b0bb93cf2587363c5a0cc30fb88204411e21f610af89bc343be2092504268578c145a1705063e85a8c170a09b5043a833d413ea161d0ed691ec43d467228a266c239c3d1e168f064787c1c141e7a4d05b482ee414ba1f9d0f7a9eb9413161d8b0b8982a4c10661eb30f6982accc11a614d36a687dc42c1e24ab26f85b53612d60b6b0fb5830ac12561f2b0b3d856ec13f638312f4a87d044321614d869887fc42f620b6115e18223c147a0b7d0abd85d347f157a4d840794c3417721ef53d728262c3b16178b270685c4c1526159305a987ecc2ae61ed304e58264cd1ea408d3fc682042a09b164105d08f01c10557f8d869887d84971a17b11d738583c13021f41174588644d71b16850fb852e361a621fff0ff88302410121f710662825ac14b20c2b2cc6996362cf6670ca2c6c8e6cf31b508d0507566361a620bb90fce87bd4f5ca098b0ac58762c2f161713044982a4c2b260b530f1985ecc3da60ab304c99a3d42cd22a450fe89523413023ae70bd883024fc19548d8fa085b045d1617050b4c562363c5a0cc30bee9a814131d508d8bdc8583ac11b65290ae450236496208c2bf86c323c2d420bd6b786c20043be216411404820b2ce1b08bd0ebe51c362c5a08c30b568208cf8194b0dbd728d7045489530d8f168330c13560bab061587cace2194d0d86988358416c23300b286c21cc18e61713054982d4c3da6410cb886c7aec19f61d7b1cd850436d1ea0830bf06c2ca42d315e0d8485958341a154e0d84c58762cac1b1713054982d4c3da668f50fe85a8361856082b11bc5c8363ffe0bd5048a82652841b1e3d0fd15f0362c5a08c30fff87ab42efa1f7d047e833f41846) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3304f982b2c811a0815106f8790c134a4e232629c56b43e060d2305fe9414c473667830f0882c4414e25012a829c339cf31a46a2a029ce5e410621fd10b8887e442d825d1323519fc4c4736798d30de9124cb52653938698858b4c6ba0815057985bcc13e615f30b898224c3d2615930569877cc2d960c330ff98332c116617b1048a9023441be1e43067885bc42f2a1f6d271156a4e1a62162d0f5282694a12648930b89827d415a6098b0bd8856b411e2161d2c495124e130e17b90b435624e468e3faf28de5224e2d5e17b90b375424e1a66342b062c85ea2fe27162d0461930d4fbaa792d0b898574c15e61f4b0ac982054753a15cb04d28348c41be1f030ad65744e10020b110f38821c414e215e734898339c3f726012b489c7aa4c37a0b1706a69584cc6ba56dd0f73821f4625620ef06165584e3d4a1f1704fa9558c185a1f3b055d830ac1656096b049d87aec19f6157b0eba82b94795d5413b47a88024f78544138f60827043fa21745347a88dc42f515013a6f182052c0270d31041887f443d824de3040a82bcc13e617130f4982b4c199617b1067885bc43e2e09f5323195ce4162e2deb1e305378e3d4a1f1704fa9558cc8c616b52b9c82c5c2bfa7629060a8c7ac15e61e430b8985b2c81194ee38461825743f3a7ae506738262c2b161d8b0bc5938342e26089305498564c16a61fb304b9855cc15e617f30fa5878cc2f660a0b0ba587b4c156609cb04c99a3d4811a08313cd19258c3d8208c10f8b827d4c8c65739058b85f943d4a55630b5a857f418860a830fb18238c570155638b1d878ec1856162b067d822eceb054963869887ffc130215a51d73832443c821f171c20827d457520c09040483234165264632f4a9e2e4162e0b690aca85f943caa1669378185a6414b20cc4b231c353477960c2cbc31c58b4118646a30fbe823f4184617c7044f82cb4115a0a67321a99e8c2f3a7c0cb3d1c290c3e9608cb066582b2c2e2608930f498564c16260ad30fb9830cc3e6609f3066987f44d34679a3a76189844130169a3a0d19309413021dd50ad29c6f283470c010b609f7543b7e50030ec782ea45ae617a8a351c330ccf060cf90f7c82e1c3fde0c710b388329c72d20a5b0b2d8256c1856162b0595820ac12d61ebb068d855ec62f2090f04ae9dc8c7412655d117393c8ec37a50fcbb91d28a4149d5723b3119b70ace474a052e1151c8e2c5a16650ad683324a6860b330f998224c3d261ff306659a48c118a16430f21856d43eda17d12c91c79042f2969238b16820c43fa21e410ada85e543eda0a42af11c790c3e8a1fa8a711c58b41186493d0ad65988e2c5a1e6505288a8449c1a5e0d04d2856b4126a0c831b7085ed2b8473ea3397a5b08e1a62162d30de9ef0c4c220b5304698a29c2e261e930bc98314c2e1609f3040a826942b5a093506948ec7c2b82160905f05ef0e2c5a1745347a82b4c2e260d33057985ea4102a0d2918c45b70e2c5a74c304c085694542216653b6185c4c15a6098b0b65856b4811a4ec306698564c15964cc2a761cdb9c1a6176c38698858b416a61f4b1d738929c2f621ed30ae982a4c2b261d8b0ae5856b4811a4cc394a98c682e9870b13187d88aac67a144c385a98234c514e17130f49858cc3e666342b061d5d0c11a60cd30f498564c13e60acb2dae55d0e10620d4121a187d94459615f30ac9822cca68721f331a1c5ca4175143438b169a50c459609f30af987a4c2b260ccb04598837c2e3a0ba8b4a1c58b4163a1f1d106f82ea45d960ccabf21c58b416a60d33057987d2c102a584310f99090c2da615d304498564c11e615cb146f5090e2c5a68f504188350417521f1d0fb285ca419e6159304995610e2c5a1f131f388224c163a08f30fb25010e13026dbd04d29acf2df07178b306e8564c2b4a2640b3c1c2004136a59830b308201c1022738384d5876ac18560b2b067d82aeceb060d46a6c1c3534105975838661827d4145a0c2d0f468baa2b307411d2b5e96ff42f3a4d032f4a82da49d057e838b16831743cba15aca741c34c412ba1f9d3d728262c2b161d8b0bc585c4c11260a930ac982d4c12e61f4b0ba587b4c13960993347a902341302083106488eb9c2f621ff13781978b42b4e09f523815bc0e11860805056182e8c15060c42a381c249c3e4e172726f882f243ee2096b0615822ac103615a10454829a29a070d310fa082574f5ca098b0ac58762c9c1a792d0b898224c15261f91042887b0411820b53050587b4c2f6268f50478820c415e25e2d04d38569c3e4e1dd504fa9800c3e760abb061582cac12d61ebb067d855ec3ee21d7d112298cb2a0074cfd2bfe5800e145a0c2d0f4682134648208d5061599632affb09f50516830b4131a73fcadfed15f491fa0c0129fe5cff64fd23178a9fec34c42c5a52fd3efec775479da31eb16f58299459a60af304f985c4c3d260ad304c585b2c11a668f5106f820c472f21fd10bd885b0411820cf10b788eb4cb5fb09a50ad687c0c3c3a3352a97ec7c3c134e3357267e828fc13ea2d56a67ecd48c3e7574fd85a982bcc3e9608150f2187b04d1fb08c50fe8523f6bd2a7c7d287ec230c3baa3ced18f58b7ac59a60981057985bcc13e615a50b898224c3d260ad30b6587fcc191608d3347a9023410623ae70f21879046abe1f94a2bed49f46ded797d9ab182bcc13e615f3059887c242e261e930ac9985a42c660c0b0469822cc17521fd110f985ca41412080906328c1daa4fb427d30de9f1f284fb507d3e3ec269c66ae0a3f263ec27d45aae547d8f9d82aec18560b2b04b5876ac90fb1f71383ec7d841021507d8698858b43baa3ced18f5889cc415635630579857cc166217130ac9985a42c6616cb045982ea441be21f30b8e85ca2db7b162d04c082c4c3e266b3d0b898224c125a0af304799c6f63eca0814a8dec27d47aad61bd8eea8f3b43baa22731055827cc55463978ab5ec58b410aa0d4d26ae85e74e5ba1ea92a8e978f4134a15a5359e826049fba6b5d3d6e92db43f9e302d069985c4c1316) (ReplayFast.packedGroup 6 0x72eb866187a3413ea16a30fa6830b2b9d70cc3327585a8c2f7a1f4d04ea593ae1002158d23b585604fed568eb8b39879cc2e260893056985d4c82197f6b85d083534aed56f6b8b16821742cba15acabb5c30b42c2a16d4a3b5c7dc4119a2cbaadb5c20042cc20810a5b5c33ece6d70c2b0b558e6b2c6d70b6d05ce829a2fad71ea730b589afadad7162b0f3d535ae13161d8b0bc59b9ac2e260a930ac98222416a61ed304c99e68ac2d7470d3f41505ae64627e82bf35c78b4103a0828b735c34c43b164e0d0549831447861466bb08895642f4d7786b066787a3c18b24fe0b935de18cc86a0a430fa582b2c2e2615930669911ac175e17b905b7511aeb06a4c34bc35c2c54e8567cab04d383534985646a30b62906ac124e511d2ad5859ec2af60c2b0595825ac3db60bdb067d82fec15761f71068a9d6c4cb5617bd0bf1831d415a955aba7ee9a072cb570cc30b3d855ec18560b2b067d82aec2d46158d0416506ae3d52282abf55ddfc410fa0b6d06b48e822ed570a512706978343cca6c22bd55c30ac2cf55aab840085f045976253b1b5d830ac2cf63830be55c2c54136a5b2b05fa923d4493e1f0f1b7b931f4a8fa0c2d05169f0ac169a0c2b1a60826ac2e76167b0495856ec73420b7d0b9e9c1f43f195b2bacc198cac147e4c7d2a959cb52c6570d4d3d15830b413ea462b0447914acaa571f4106009b52a8a576f83202185694fc861713058982b4c2c661f730b659a3d4ae8608d30f499224c3e6622d4a315c7ee459557a2b8f9d82aec18560b2b0f5d833ec2af662dd1c185f0ae12d60cfb3ad887dc298570bf5124f5d0ae3fe21fb111a3590ae18b25e00a215c7ffc2f321625167096d2cf59656cb30de9472cff971fff067f87d642f4d4fcb8fff82e0c909663cb047f833fc2dfe0a5f0fdf85e9c3eb2504ab1e5c7ffccb961625068985ffc2ebe097f04ff9412acb971fff39a585e6459c25b4b3d6595b2ca3975ecb0bff85d7c12fe4acaaf65c7d642d4e0ba70b339532aad971fff058f87d64194d7acb8fff857dc3eb21e26a565c7ffca996085704ff8319c12b216cf33189844472f2480aaa65c34c43eb21e5906ac8309c134e15a705938349c1a9a09f51453998c4185a39790bd887cec11e20c2b04b58d4bab6971fff040387d642b8d734b84009b52c3f020b710f6387f1ca0956d4b84009e52c2d2e1777042f88ac462a5794b8f169c52c2ada1d6d3a255c52e3c5a7e4b2825825b4e4957e4b8400878b4194a0aa504cf8bbbc1a9a0c2d0f9d830ac17b616d4a525c27d4157d724b840087ffce896504b0bcb827fc7c6631c0a625d28a4159d744b84008795c117e0d4d05df827d46561684b84fa82efa90970d313efe858b2a09708010698858b43c5a08c30fff9482c14ca09650f608270415824e0d0ad682694ec160b5304698334c2e261e930ac982b4c169616cb0f9982b2c811a20df0f2182a0c2bfa17fd05768338c11c60ba9294485ec411e2458d2245831243c921707047b857dc156e167704bb8344c1a9a09f51297830b4180a08bb22a8828e289171fff2785833fc118e0997060f85e9c127e168f339197c2e520269390b7d53c2e3ffe530b14808344c13f615c7042b82c7c3e561f6b1a9754c2e10021fff26859942c170278630ae35342e3ffe1fe73c3182c7aca171fff38858215c3e2e0ce7309a82c5ae2171fff1a9799e0c12d6173f0adf830ac1a9a244abb05c7f442fa20889347a82b4c2e2616533a7e85ff43d21520b8fff977cc2b8e08570afb82c7c19fe7df333f98e5e490160ad30b8982bccd7e5480b8fff8db0411e2352f0adf825ac3ed60c2b0f9587cec13f67582b3f9c7ffc11a61e9304f99afce182a1dd50adf85cfc13ea0d4d15585f7ce781a0800aef9c2004b3e62901068985bec118e0997047b8c782b3e766f32f1987f9c183e46a3159787cbcdde642333b795bbcefe2654133b79c243c3f721faeb379c20043c5a0c490524879242e0e08f72799834dcb9e61fb90f5b573ce2c5a08c320b982d4c2ea608d3066985c4c11261e930ac9832cc131616cb0619826cc13e60acb20468837c102a0c150f21826943baa0c95054a857f42b5a09770b3b87c0c13ea0d4d0691830b417fa0ba3045d82adc2b92162b15e187a6c2e6e0c05051c505ce1a62162d1cbc921cc134a0815057985bcc13e61713044987a4c15a61df30b6587fcc199668f50bd89023410620cf10b788790c3eda17950fca87754122948738b168230cdd6617130b2982bcc3e960c150eea825dc2cee09f506a6830b43e760c2b04cd9a6ccb366792d3f898ea742b5a08c5347a8590c2ba61f030ac98572c1a4559b3a0d982adad3677ce90be885c0c3f220cb90f5b506ce2e221e910478942cadd670d310b1682c4c15a6098b0b659a3d42f627dd50ad69023410621fd1047882adc2e2216c10460825dc13ea50b30b3b8775463d616430f818787476a550b386a6894bc185a0c05045d9154418714f338698986f4a826167706a687adc84663979041887f44fe26171129c985b04156e09a50bdc9424c12ee171304fa82b4c185a17b1045d823c42c56252f0f4d9f8ce180a0c38af19d9d4c118e09970bd396b4c127e67230b478ab0ca82616d904b785ee4c066423385a98234c19a617130f498564c131616cb04f982b2c811a08150f218590c134a46d2b019c58b472f208310fe894e4c3f2216c104d29424c2e260ad304c585b2c6a0215ad2046823c42c3a7ed30f9987a4c199616430b81886443ee216cd0b4282c245e561eeb049587fac3b3632cabf69cc0b42f520a2f062c821f4119e364d108651b4e146608b3271156b4e1a62162d0eea9d8a4182a31eb057985bcc13e62deb0b898224c3d260ad304c585b2c3fe608d3347a8837c72f208310fe88d4042d8208c1067885bc4b5fa1f94b3a9c20042c5a08c338a99014c118a68f52a0982b4c3da615d30b8982a4c2b260af30fa58762c2b960815106f8790c134a4c52b8a9c20042c5a08c305a985d4c11a60cd30b898224c3d26159304c585b2c1866))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc129fa96b1af58f1fb137ad56b1ea88e0cf50f7a9531c3f624d46b163c262c3b161713054982d4c3da668f505e85531ea30e57470f9d822ec15760c2b0b1582cac12d6175b0f1d821ec3b561f711fe39051c3dbd57478661828b4185a0a630af185a8c19f64e4706159561c13563158bea3c7ceccc8e0c2b2b1d5351e162a174d061687cec11760abb0615858ac1656563b0f55876ac7359414784c68dea4102209f10f5a5391e145a758304c68e3f2cc8f1f3b045d832ec1856162b049587aec18f60cfb043d823ec448a3fc711998250ae88f7feb17405511edb0e7b872c43834c4a30e36f73f418262c3b16178b0b8982a4c2b260b530f698264ce60e17b11cbc9cb52f70f1ff13a159fa0c2b167d1b27068224c1aa61e510fa09596adb0f4cfb27039061cfa0d5587866182c54145a0c2d053187e3464820c2b0b9d5461ea61a62db243e5061eded6098b0ec585e2c9c1a171305498564c3f220b530f5987b4c15660993347a820c4d9f60caf2c439ac1c2e9a0c2d0f9d9c21c1856563b04a75621efbd67feb220d9846ae10f0d31358387fc42f623ae70bfc82d8413020c6f04f487d042f721e69068c98cb2d60f43070bdc831bae60f08f11d7398fec46f94307a883831bafa0f410704a7984448cd674fb299887fc43e1208310648831bc195e17b92883d37c4c20f46db0fb85041ea61a62db2b1d947d490f94e078f168330c18b2085904a782f3c2e7a0b3d0fde82ef4dfd952078b169ffecd1ea631b05a98234c19a617130f498564c2d961f330565902342f5220df1d508790c2e3a6a9abffdc58b415a615d30b898564c1a661f4b0ae585ea441be31a1204685c747b421e42b1fdc7d04130143fb86988230c9a1a17b10bfc827a43bd21ef10f349916c191a0a8d068c85874145a0d230f9d8358c18560c7b063e53bee1a620d490afc8993440920d3305998cf2c554e1713044985ec4196609b305b08af0ad9f7792d384d533ee13ea1edeba7dc34c4c222533105a48eb9c66e21fa8b47dc7ffc3efe08ff067f82bfc3e8e08c70f4b8265c3eee081f062f85efc2f4e467b04c4832242d121fd70fb8825ac16d61f6b316d830ac12561f2b0467859ec3c5615bb04fd82ee43afa38311122828bc3f3231790b479d9ec46f21ddebb3dc579412ba1ef524ad519eea7b608f1313d9c9ec17721fd6b93dc5a843b72168eb13dd96ec3fae16a1263d85a3ad8f73e7904d7531ee3f820b211e6087a846c9a082b0f15834ac3bbe0c2b049582cac135615eb0b4d87eec2cf616fb054d82df4c1b60a3d04678ff1cfcd60c590408879842be209f12cad826bc698a38c520b587acacb7716d10fe0918ec2bca74bb0b4787bd4abd6172118bc820ac3c56172b220d830ac12561f2b049f859ec2df61dbb0eea9836ca62a0c0127e5904b4f5ca5e2d0f228a692e9771ea90f7a978ec140a48bb3b1d9a2ee12ba36f6a45dc20043c5a0cc3058a9f7acca76167b0f3d830ac2c561edb05ed87aec19f61dfb068a9596c2f8208110f6a877c42f7a1dbd0b5182db41a7a1e0304b1594ee16fa681d332e830ac2bd6169b0fdd8ff1cfc7617b904b75f8eefcd63326af1dc26bc55862e753f415d8eea61a707cab1dc7aec19f660daa31dc777cd3b6168f11bc820ac3c560d2b0b95830ac12560b2b0f95826ac2bd6169b0fdd859ec2df60a9b0edd82df4c1b60a3d1fe39f9ac119e0c590408879842be209f12cad826bc6b8a34c50f5985c4c13166f6aa9edd276c2d1e31790415878ac2e560c2b049587cac2cf616fb0edd9836cdeb569dba82d8777a93b71ea925ad87d043f820b210f90876e43fae1ddf236d87dc4136a6adaa36dc25acc5b65adb86159bd6ad5b71ff1296d9136c127d52db8b6696aaac5b7096b05b587dac1856092b0f95859ec2b7609fb306d5136e3dea20ab3f418562c9c1a089306a987942c1b70b7d284d875f2feb71e79050187d0adeb70b15379853d6e67966631308882604d1ea3a10bdadc2bd49ad67e83105552d6e1002655b1f19875f2c6b716cb04e585c4c15260d3306498762cfd0621f2b2adc20047c66615b05be5656e1272545b069c5256e1a424340b8adc27ec7061515b8b6289062c2b70b15372d87f5c8cb63cc0b72dc5b44162a665b2b2dd41341001665b91bc9196e10561e2b0b95830ac12561f2b0b55826ac2df61dbb284d8e6b2d8b7385b1e605316e2f720ab8ba2dc59d42d69545b8bdc82b62c8b7162d0ba482d247b81585b8ef587a6c90b77e6b069c5c16e17220938a82dc78b43d520add3bcd825b42f2e588d04335de6e8f367b9b04d08329a8f3709a105d35ee6e973609a10bd35ae6e94361d7ca5cdd4e6c13421e26a9cdd0e6c13420c26a1cdd966c15121e890fb882dac12561e2b204d5966e19860b15204d820ac3c560c2b049585cec3e76167b05b585bec16fa7a9b0efa9d6c4145a0a630fc65ea6e101a7c9b1f7b5aa6e2c5a08c304c585b2c2b5a1dfd06915f26e1986080d0516885a41859749b86988224419223300a24dc7b4c77c215acac4dc2314d1ea3f2b0f215c26e19220980a84dc78b463620cc2a04dc200415421640af8dc330c162a1edb05ed833ec1a2a16a30bde82b52b6371fb90f935ac6e101a0a2d0616826347961631b8fe893b0c55e57d1b84c58762c2f164e0d0b8982a4c2b260a5105a987b4c13264ec304c05c46e1a9a1df506165846ef7d6601b3a0d5f86e10a217b0af0dd386cf5da0c8ea70dc58b411867a6b0fbe823f419fa082339355a86ed4521e0ea50dc90242cf5721b843b824dcd4520b36a10dc343c153e164f062c82574f421741b8400859041a9a5aaaa20dc20ac3c56172b0615824ac3e56167b2e7a5806e10e253eb2bf55ffae3e760abb061582cac2af6665cabf5dafac162a736b332e5efaed03a45eb35f5c55ec16560abb26c154fae162a1f1725b59cbaafbd709ab05d5830ac3e561d7b332e557ae9ad67ae52b91517ae162a530d340e859ec12f6157b0615824ac1656082b04b587b6c17b60cfb065582aecb6d60d152e758c5e43e2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d1b270687c5cb92e5563057396f5c18b2480f1d7385ec418120cc50af3827e43ff217b92c588348c18560d631dc05203e11860981352085b04198a15e70ed485ee412927bf70afe8310c19c60a82bdfbc78e42d6a59570f4d82e94dad657f0b1fbc58b4cb6e5887058b99edcc2ee5f770f8b975dccdee0b530ba98334c2e2608930ac98262c2d960c3305659023441be1e4305769388acdef1fd104189b3dc2e260b1304c0986f42d8209170bd49725c18b20ae6b67bc34c42ca61e910598882ac122e60f704c085b04b92e50931ee182b9ac1ef6b3d1ee19725c15cd5f778f8b975dc3f520ba9062c82b9ca6ee171305a987f442d82507d3ebb54dde1626098130de9f5deb92e0916aebbc34cc3e6617130f4982c4c11a6098130de8e5e4122e5c97057383164e9f561778600941f4122e6877223b834cc16661f330b898224c3d2615e706598262c2d9609b304698332c2f7208310f2087c5cb92e0ae7062c9e6c288ef1fa9062c92a5c15cd687784a482d241a820ae7041883014514e15e70f7385ee4150a3b73061c59ede2c5a08c50ba29a3d4b1360ad30f6985c4c15260d330fa58762c3f5217a90b2182bb4426d65b78f7a96a5c122e1f1705739558c18b261112deb99adcd1ea0ad3331885c4c16920d330fd459ade946e6631325b8f70c3f5217a904a49d35c2bce17130bdc87d2ce7ae5ad705e885b04c8b564b78b16834cc166617330f9985c4c11260a930f4982c4c19661df304c58312c2d961e5304d985dcc3fe60d4b05e5875cc3c160ccb04c0902348c6e17f905b08331497ae17493a6b856b43b4a4e370546878f4841a720d04f485e0c16ca1e690b8c822729c6f08c306918200c19c60842a31bc34c42f621e91042882f42946f08c3066182d241ac21fa9069982ccc2e661713044982a4c2d9609b30eb99023497ae09f90ffc8348c1ac616a3067d830ac2bd6169b0fdd859ec16fa3fc73f35824e2b7af1e8d048182ad297af415706625cf5e1a62162d226b8f70c3f5217a904a4858a4e9ae17130b2987acc3e961e91067882bc4b5ae15ad322d8762c605a0a930f7382acc150a1e690b9c827a4bbce099aad6bc58b42c3a0d290b8e9655c130215fd06498210c152609cb20465d35e2c5a0b1304c59984289af0d310b168230c1a660b330b9987ccc2e260893054987a4c131616cb0f29826cc17961d730665902343d220cf1057885bc4198a415704a485d242b5a161d2cab857f4841a084306718348ab2af1e2d0b5a878e4174a169b1b8182db282af08c31fb88e0b43bd16e57869885b649e2e5f970648822443e2e78572d4b8574415ce0c591326857e4740a66310b998204c2f620a930642875cc198978579d9b82b9cb34e0a2d0f469d60cb92e0cfb0615891a2bf2f7297057396a5cd1d6650d046c9a65c10621e45347a9626c2bb20ad30f698574c2ffa1f490b8982a4c2b26083306999f3a43b1615cb27115a65e2c5a08c305a98334c2e26159304c585b2c1596408d1d4e8837c3c864697869187c0c64c15a978f7a8245c952f5c970f8b5ca5e4c9a0d490afc834cc41aa0b32ae4bc78b4b34e7583067d82bec2df60c2b0b15824ac2cf60d3b0add82df43afa0b3d05b682394133a4ad4a78bc34c412ba6f6b0b2e8262c2b161d8b05c585e2c2e260893054987a4c2b260b530699859cc2ae60b730bf98582c11160a4b0ee587f4c3da60bf304e5829cc132668f5204682364c42e5217041887e0c2fb20bd90fa4877e4fc360980a90bc7b44d9f56217869887ffcc58e4e0d0648822443f0609810ed285ec43e2e4fe70b22857e417f21ed9049e85a343b52720d06609d79a9fcf08c30eec9a19c2b520ae706629669c190a0a2d3ac18348c191a0cfb0fd19779e18560a3d0b3d82df2ebcf08c30bc282fe43c1279e785268348ab3cf7feb388d5a79e11261fd2a4f3c7d242e8171e7be8d9a99c10ca7e83060a5fb9e12ce36ef1f2c5bb9eb6d609ab0ed582eacfbd6530d061582cac3e560a87067d82aec3af60c5905be875f4b1ce1df50b239139c2fea1e06a273c5b442b72767aac73c330c145a2f4106165c39ea7ea6767067a9bd9c2b721ef524335bd9eeece3e590f335dd9e7cb21db935b359d9ec6ce53670edc8cb9cd6cf0cd7041b82f5c814d536799738799ac6cf0d310b1685b442b72486706909621c9cce0a110b088565c1a2e17d10eea82d4c11a617130f498262c13e67e8310765399ed8ce4667066783164ecf54667acd387afcb4cf09f522335a99e15e609f30b8987a4c16260ad304699a3d4c6356c67a0339619cb34e44673233c27d43bdd4467861685d34a30d5867b50d8313ad0cf0d490eec5219e2dde1e1704ef82f7c814d406786988230c814e1e0d048683434116216b104e185f0c9b4e0bd71f2c8283419ea09df04ae9b69c994e3cc0b6d3d909c2e9d4da78b689869c3dea53f504ef5169e185a174d27235669e3e760abb061582cac2af6563ab0d3c7ffca94e0b69265388de413be58870b1f877545f567e830f2e8262c2e261f930bf98292c127a099505ca856942ec14ca784159eaac904d54a78ba783164a7ea09df04ae9ee82d14f0abb0595855ec16fa7d470ebe5029ed84e167b0abd875ec18560b2b0f95820ac12d60abb05d59389c2da258873e939289ac64f0b150fd88e6b2fa4f0cf50fe088de4ca4e487d3dc3933eaca4f0d31267d9ee1c6dee7e830fb88762c9c1a08f1054987b4c2f6208512f4a5389e7982237935135589e19860a2d0616823343e9a3680b513d489c944f0c2d0ba69f0aaa44f0cf53e139609c90f97c278bab83164bf8d6c2785be875f4147a32e722135909e18b226bea213d9b1cdf8e58278fd88c31c658d48278f1585cac12561f2b0b7d876ecc1b55fc7bf638275adf8f53c7220d821f4d03a744711bc87d5c2eae0cf504eb82164fd8d53c7af639841cbb8e28a911bc5771ea30e51c7045d82aec2c560b2b0bad878ec10f61dab1fe39051c3bad51c78516877c466ca7c2abf63c25744d7d5ec7867a87f04a7ea09d728c39a2eacd8f) (ReplayFast.packedGroup 6 0x4fcab03fdf4fc3dea095d355f826a4e87e171305a9820cc15e617f3375f8943c3baa43bf04e09504cd87d43bf8698858b413020c9304c982a4c2b261ed305f985e2cd1ea09150fe8820c4b87e0c513a4d8e13ce47e2f00b75fc58b42b4a0d4106648205410621f1d224d9a3d2d57f42bf06009cafe3ffe6fdf283e85cfa857f64bf0fa085b0413824e0d2f069b08c9f9564bf8b1687ffc13020b130f8985a4c2e2608930f4982d4c1a661e330f8582c2c3f5208592e1f8929cf6b61729049a85cfc2e3a1f1d0eda8213496b97d3faaef87bd4e87e171305a9820cc1a6617f304ae834c42c5a17a9062c85d1410620d41361f8260419260a930f6982fccb87e24a73dad85ec4e9360915391fc5bc419e21dc904d2823b42f295c3fa83e9010ad87f1f41130893f2ae87f1fff05898262cfd06742b27ef856fc8b4e0cbb0495823ecfeb61daf0fa49ab7adfbf0d4d25ae53f7e3ffe55eb0adf9169c3e760abb061582cac12d61dab2eef87d041802484b3ca55777e3ffe098105a4921f42d9d55df84ae87bd4abd677ef05d4834cc3e6617130f4982c4c15a616330fb98262c2d9608d30fe89202c10a2507d2ba182602d5bf09810fa08d022e5bf17113a4d87fc43ee2098d0f0287d842fe14cdfb1af9c17c120e0b070bb38589c3b1253f5043b876e4febe0cf50f7a9ed7afebf475f13188255c1a42721b2cd39699c3ced475fadaf9ed7e7cb20956adafc5b441a42535ea5afc2ea468620c14a9afd8e7ce435635f8b1682c942e4a1f250bc38211c102e0a170fb782e7c154e1d8929fa82a7c3b72095d2f2f9217c3dea765eaf2fc33d4ecbe17f50b6b5d97e1a6216d106909621c102a1e9f057985bcc13e61dd50b898224c3d260ad3060587fcc11a668f521c0820c42f620cf10b788565290bf3e590b6b5c17e1a626d9f0f8087e842b621ffb06038331c3b8e1d8929fa8291cfb3e1db921cf87bd412ba5d9f31cfd669c88cd439f9f2c8581afb3f09f504a35767ec8560c86b6cfc58b41186649f0fbe823f419fa082306118288c2f8e0c570b2b8299c3b1253f5041f92a7c19ea470d0edc9ea7c2fea1636bd4fc5b441a420bf5393552a7ea93e16d10adc834843dea470d2c439c9acd14e45a70edf5527e7cb21636b24fd093c104e0c2704538769c3f4e08070edc91c7c1a4e62db2cd395c7c9e3f0a890f4487dc2ae3f33333ff759c7e2fea0a26a38fc2da418b24bef0b8497fbc19ea21592a0f8289c2b4e0b1522e787a9ce23a45a72ab187cec11760abb0615858ac1656096b0f55833ac2eb6087b0abd82df4147a3fc73cf787f04d83e521f049887ad41aa22ef6a90fc76442b2217270fb887fc49df56c1f8f1682c543fda17a4aa0fda3d43ba209d10ae882b4cc58e171337b5834cc3f520b4933185ffbe8b4e15a6aff7dcfbca7de65cf3bf7da3d43da60a9306498762cfdea6f6b33db52fbe9bde15a6b9f7c77d4a7df1ea73ef79c474bc9d7def8f539f5ac6b8221c2a6f7d00bc19ea6caf10ac87f04e3dd79ef8ee29456c131a15913bd85c7bee1de1ea70f7a8289c4cd645a70f9d822ec15760c2b0b1582cac3e361ebb067d877ac3d36087b0abd82df43afa0a3d3f358ff1c448a0b27389785c9c3b221e39049885d4415b170ef8af2925bc16fa1d7d051e9973cfcde16c50ee29169c3e7608bb0615858ac12d61f1b0f5d833ec3bd61e9b043d88914fcd63fc705939c4bc2e4e595b05c887dc4d2df174d196d525be2cf6157b061582cac15766b1abf37d8fd4b3ce45a70f9d822ec19760abb0b5d830ac2c56092b059587cac12d60aeb0f8d8266c12761ebb063d833ec3bd61e9b043d85b6c2af60d5b05be875f4147a3fc73f3588914164e2333389785c9cc35e098b0ec585c4c15261dd30f5987b4c156609cb22d79656c3c720ac5050282b643ee208d11e39516be1002171105c8859043ee21f410ff890feac35f080137b58cf2cc22221f3155382cccc96e089305a483584136616410ef4877042f8209f90bba878543e6a585ab657c2004138a17c5041282a243d121f7104b5835ac16d61f6b0615858ac12561f2b0af585a6c3f76167b0acd829ec3c560c9b0add827ec16fa1d7d1c1888914147a3fc7059388ccc3f827e6b389785c9c14720ad90b208770417824c5ab897c35242bf26a2f37b587ea49df60d330b9987c142e260a930b65875cc811a0cc4b517c262c3b1617130549834cc3d66157304e5876a42dd2408d058c83312c85f08010b8898b1c2c827e6b0bc887e4417822451051c500bec99e711d37b5821743d4e098b0bc5820342e26159305a987acc13261fc12ae7820942b125d4f051385c9c3fa2521704185573ed39e65cf85139173e791224a90fd88a2a2d39f0801041885c44d9f6172722d387cec11760abb0615858ac1656082b0f8d877ac3d36087b0abd82df4147a3fc71f2282604c8b60d610ef49f9ac13f2595ab267c7f04c2221f271d9b85c9c2f7209f52f2785794ba9e63f512548289c106255913a7d85c443fe245a7045d8c03c2c561e8d0b028240c3bf6585b04b15753e2f8a1589054487a24144e1f710418825ac2e220c2b0af585a6c3f76167b05be8ff1c90b55e4f8f539780440ee0a890f4487dc412d60b6b0fb5830ac12561f2b0b3d856ece2b5424f840087624ddce70e706088784412220d11058885f9c152e0b973f7385b442b7220ef05c187f048f1d5f8f8461832143e0a0d230f34878f42dd1478f84619b95c13ce63f704ae9bdac10ba091704c58562c3b16178b0b898224c152615930ec98594c16a60d330f59855cc3e961dcb06a987f4c3c6608f3050585d2c3da60ab304e58264cd1ea408d270785bd4b52e1f830f8b82b9caac60c592deb9679c162e670f04c0918dc2ff20b6106629023c1a460a8d21065023e19860d63044285a8c3cd20cfb2ef3827a2ce1f0d3104618300416920d610bb2876a48a1e62c70f8885ec42e521f0504f0833143c121ff93cf35143e3da2174106988230c2e521e510f828278414120cc515c087fe453414e0f86988230c1986))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e430b81857f57b4283a1fb50877d48efdbda18f168330c3dfa09fd0bb785ebc3bea78ff0bdc87dc412d60d6b0615858ac2d36159b0b1c82b14117199a185b483164ab225330e4d0c5ea41752302d062c85d143e8aa1a0f0d0cb82499bda1a1e350bba85ed42fea18ab7856bc3c5ef4a105677ba86165e09cf0bb7bd2842f5df6a1a66fada86736a2880eb50c7ffd2d4317ff04ffbb2843fbdc6a1b4cb930d41062171304ec8bcc3354322b122d37aa862c5a0981058987c4ce9863e71359e85c4c1126092d069987d2c2e960a8305d482bb46951eca18efa87ffd494245a70adf7d286180a0a850bdc82494d41a0a5ad250da8343e75c4a18fff857941a42a7210bcc825642cb21f5905ff85ffc3f2e09f7068f82d7c3cfe1eff04ff85b3c125e1ef504ae8a29c78ae33cb15539a3d4c636480b1cbc8c85b2e431e2d1d248cb0b4e43162d0fffae0843d0217890fc4821241ace09b70abb833dc15ee09f70efb82fdc16020aad266f85e7417520d330f99822cc2e261e930ac98314c15a60bb30fb98792c2d9608d30665857ccd1ea1ef506988330c3ffe08310fe885c443f22aa216f208929c14ee17b10ef085adc11e20891065b8837ce43631a11d50830142f7217030f5187af5b4420925052d830ac19f60bfb10e5768862e0a0a850b4c87cdb5443408d106f9c86c3c8617030afea90843f4a1f650eea828543d4a1e7704fa9558c8b4e1eb50f9d826343d1a0c2b041d824ec648233a2d210d2d7c3baa0a774c60879db7043162d28bfa0f04164a1725040b87dbc173e165f0f2f87d7c11be1e010b8085cb4195a635f0bce87bd4102a0af30b79827cc2be61713044987a4c2b260ad30b1985b2c186608d30665822ccd1ea0831210d82da4811a1e4361e082ea43f5208590b9470f0613b21dc8c1e0c58b4118685c10bbe87df411fa0cfd04118308c14460c570eff9337c2f3a1ef555209c9ab0b83162d0461a95043dba09dd0eee8588c3c4615970aff834b43e5a1ec305e19337c2f3a09b5552087bd58582fac15c608ed1488260d3f2f0d8234c1a9a51ed0f4992db43e66302d0b177eb0615e616f304f985c4c11261e93056982d2c1a9608d306659a3d4fbaa0a831f0f70b071182b8c1057985bcc13e61713044987a4c16260ad30ff98322c11a60981347a8569475ce08310b469648b71830c150eeabcd03318309f506a6947b4afba45a6c460eb505e68208550eea9cb546cc60b690f5f827d48b4e1f3b045d830ac2c56096b0675b2d0413020b13064985c4c1526083306998252c3da668f504189cb7c3b9208032f1172d062b4a3ae741a07cd061a7e5e1b06a6947b4afba0c2d04fa87afb068336730b798224c3fe60c8b0b46826535a830b53046985c4c3d260b130fb9827cc428639a2d2a0c34c594820a110b0887ac413621d97052b858041a024cdf0bcebd90415ea17d105a98334c2e2615930b6582b2d3c81de418eea9b0033c833aa12119902342cca6a9b0f217d9062c5a1ef528e685f4410aa0b530669908cc2e2615930fb985b2c159628ded520c2fd4dafdca4184ae834c41186fd0105d88587c3e3e1f3105588570c3f861ef54c40b7a05c70215a563c085c4c16260ad30b19877cc13169f811165827cc2be61e930ac98234c199608b310f9b010410620d410fd494d0c3e8a0c830b2170106118a17450b2185ea419061728cfc0c21942cca091511c08332489865343239182ccc11260c8b0b4671e0616a60d33057987d2c102af3810fd483504f9d215b50be87ce062e8a1f450fe8856d42c85e38184c082c4c3e260c9304c985c4c11260a930ac987e4c16a60af30bf98222c3e961e8b0f6982fcc2f16687f048a82535930209a51588859945301c9818b1682054583e16650bb088e0503021f6d0b4685e5303030a430f21856d4d1f9de818600829443cca9c8104d2b4a05550217130b2982d4c1a661f4b130885f44118a17450f488790c13b21fa8d540c242c2e16168b049a825341769d2818eea8a8cc768a298105798320c2e26090b0b8589b0b3903162d1de88ccc472620af304f985c4c3d2608d31308823142e8a1e430bd487ea415da74d6cc40d919c10026fdf04f787754ec52227318f582bcc13e615f30b8987a4c2b260c0b0b458262c11a608b30f26887cc2b9e8b0106009385596021f3b0615820ac15d616412a3e85d343ea20985058472c068b4e1deec580c260414ca3f730b168e90c11aa0d290f0e9b8e42f51fd0186988230d12021e0d04868343418fe1d7f045885ac4138617c3266f87bd4f5da0b697480858fc985609b554807a4063baa2faad480c58fc1a9a77ecc480fa80419ea684b0f168330ce856d6010bee830f46382167b0f3d830ac2c56096b068d87dc498961e0518d1758061a62162d2b7f9e1ac180215a50eea882ac142a3ced3cbe7a80610021e2d06619fdfc180245ff420085d34185a1f3b045d830ac2c56082b041d824ec3d760cfb0efd859043ea217c10fba875d42dfa0d35353f9337b08031e2d06619bf7cabfe0afd0b7e87bf413fa0bad045f877543dea0d3110558989c6ce60b310f8482efc13e615f330b494bfc3d26159305168234c1166098d0fe882ea43ee2176f0fc8858a41ad616b90b158566aabff1ef5283e9f2aa8bff31c10b3d855ec3af60c2b059587cac12d60abb05d5828b4185a08110ef888a22adff577f3c3559bfe1ad6162b069d8200443221dc10be091b52a5ff0b150f9d822ec1856162b04b585d6c3c761f7104c685e94116978ff8fd885d34185a1f3b0615824ec16ea0909126d5fdfe3dea577f23bf9e1acdfbe08beabbfc7754c37a2f42a3bfcc704137e167b0abd830ac1656096b055d90dfe145a0c2d04c688a22daff4cdf1cd09d5fe3d7615bb32bfc30ac12561f3b05b585bec185a75b11144545fe3ffe0bff0bff87e5c1a3e0b5f0f3f87bfc13fe3b63303f85e743dea587eb53fc20043c5a0cc30fd885d343ea224db0be082b14768633a30b5182a743d1a308b05b6561fe90fe72beb43fc775479d9487f8fa083004ed56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9050b51758c61986157d0acc85cf45c79c6318b9b83165d862157d1865828f47f8e9231045b881242b320ab70b62828e3246333cb15539a3d43d6e712f055b85ee41471dc318b41831e41685ec318661829f55fa20d1919e58aa9cd1eae0310bde894bc2d46098d06828258c12060ab71326834cc2e661713054985b2c3ae6408d6e28780c619860c7d11998358c3bc61eb70f9c85ee4740a0ab6d7e8c22dc3d6e0a8504cc7df4619860b7d0ebe828f5f3a2edd1045b87ef42d461663043185cf42e6e0c596ee882adc2bf20d4910249bdac13161d8b0b8982a4c3d660ab316c477746147216c504cc7b74619860b15068c821650ba225d31fe387cf42e6e0b232a0fbbb430ba399d106617e746198677ef68e8a67462e7a16a30ef187b8ca8fa1eb7046885ae3a3a30cc3058a8974c7f8e1f3d0b9b82c8c18b2f6d1068cbbb46e25e0c7d055b9c16c4a5df6d1845b87adc150a09250bdc82add8ea20d4937b5821741316158b3c9685c4c11260d330f1985ca43b51d2d185be9639c3af9e2d1840087ffda6a20c110f0885d9c2fce0a17054b82e5c2f2e08570b2b8795c184e0d130f1a87d6499be20ef546883484122ee1617468fdd443e2da8d18f1687c5caac6f75114408245dd2220b1706a6830b43e760abb061582cac19f697210abd876b43bda2caefba8c7aec2b760c2b049587cec2df67582e3a8ddfbcd32ec6610fe8930d5f4c217130b60834cc2f520ba90fa2b1a83a6a31fff76888209c2c4e08a705538769c3f4e086706338299c2cce0d130fe0b31442f3aec515628830d4e0be9ee13abf85e643d8a0bc50fe2879641ab20b270693878b419866f6b04c58762c2e260a930ab987b4c139668f520468569c8b4e1f3b045d832ec1856162b049587c6c13360cfb05fd87eac3bd61e9b0efd85b6db8a217270f93ae6442d4609036228834f4fcd60b6d069c8560c1722642eee28c230c2bf2f890f628c77d558a3711d0f5373147e522172768c88cccd08a20c351d35ba4443d4dc4518f468258b08a39ee13abfb01443d4ee9110f7ab22442f321e5906ac82c9c1a4e33cb190b830048855c0518f168330c2bca288170b085e643d8a0bc50fe2879641ab20b2706938a29c67962aa7347a8569c8b4e1f3b045d832ec1856162b049587c6c1336093b067d82fec3f561deb0f4d877ec2db61f275cc885a8c3d1a090304b1828f41a7a7e6b05b6834e42b06171105c8990bcc35e0830dcc8c20043c5a0b4d04c185f8c2b7a0b6d05d28a5c43c29d191f548a5a442dea74c30f939f46c2f7252070bcc8316410b2e161069382c9c3d760c0505428922b2d231ea7057ab58042f321e5906ac82c9c1a4e9f6127ad7aa462baa0c351d35a64443d4df291ec4887a9c186a08c30efa9d5fdc2c217990f2c83564164e0d270afc8993467960d330b998aa9c2e260a93347a85b2c3ae6408d7c48dc4bc705a0cc4ec48c5795e122e91164486a2463e761fcce448ce9ac3dead600f848c230c2f321e5906ac82c9c1a4e635b1453857e44c9a0d4919e5834cc16661733155385c4c11260a93347a85e4c2fa60cb305d985a2c13661d73394b8224419222041261a82604bf1e0af50f68878a42dc215c1066282a643c120a650bb185933da231fff64888b94c60d63a6b0f1a8348417fe1f9704fb8347c16be1eff74886e4461ad21618ec88c3464742d9911857a9c79bd223095d0f7a93c8b92231fff6e088a4041a260cfb0b7d827ec17fe17ff0fcb827dc1a3e0b5f0f3f87bfc13fe0c2b049587cac3e761e2b0fb5b284419ea15cd0efa87ffc3fbe0d2104ae93c8c4a76173ee508c7ffc46f21fdf0690825743dea742b0fb893c8c2e7e0d4d131485f33b823c4a142f0aa78419eaf8114608c30fc177e23790415878ac1856092b0f9d82dac86fdf8118fffb57843fbe17df0facac7843dbe88118400878b4eafe9ee122d39558d54821f3b045d832ec15760c2b0b15824ac1656096b041d824ec19f6175b043d877ec2f761dab0abdb8f84102216411bd49a9fc3ee2547d04f887ad42bda3fc73bf885b73c7c30cc304c687a342d4632411da18936bbbc31e2d066182a7416da308b04f685a8c3dc6157ceaf0c7ffd8bc209ff0fac91dfb8bc39ee111bc617863ffe0af704fb82fdc10ee1f597b506a7863f82d1e0e4f0c58b411863a9d234b6c7863eb2ece0e8f0c7ffd29c2179d40f087d652d4181e18fffa33848e1aaee14b5067b861056657f0f156bb863c5a0cc3767082bf42dfa1efd0f8f8237c3afe15ff061f9bdacefde098b0bc5938342e2615930fc882d4c13261df5041885c44d9f60bbf5ed082634145a0ab51de0822ebd9c34cdf0befb338752c22378c670c7ffc3b2e1f97052b9337b29c3d6a10facae3843c2e1d97052bbda8371c3a8e10f2f8237ded420a9ed470ec3842efa1dff7b50820fb61c3a26174b085bbc13be0bdf061f85f7c90ce565b57b0be9833ec328a7135393b0b5ec367b76330832bc18de17b949b082f3c10b228a7267d8eb9c10620d410f6f87ea41a661713056988a043fe245a726f88e18326c31e2d066182a141952f96106158286c16361ebb067d82e6413320c9d0fde829f412d20b6d0b51830142bda696f1ad37e58614b60925060282814deb5e961d0b0a0e8352c3082b0b95830ac3e56167b0edd8c705c2c32881266f685863c5a0cc30b7e87bf43e4208010b20820ac3c560c2b049587cec16d61df53c7f828b45dee0bbee330c3244d32e0830fd30c26043e26099304498564c3c66178b0b168f9c5d542171d0b9482164e739a2618fa08300528c2ec61663087c7c2bfec460f630c5bbc17bec460e630fd1842c3ef6a0fa30c200588c21edd70d06518618fe1d7f7b508277b88c3c0610f1485b05e0c20c3f33db87f44d32eeea1062c98443e0c3bfa17fd099edded421fd134cbbfa8380c3cfa1061fbfe862fbe9fa0dfd0c3164c22299a0cfd0c7b7c100209f54d5073e861a62c9a1069987ccc2e261e93056985b2c11a60ccb347a87f44106239793eea87e442e2217b104789023441be) (ReplayFast.packedGroup 6 0x6c5af964ef52419ea16bf7264b0b24b5b63628e164c23c42b226c7b0b3c82815399336290615831ac12623cc10ba8834acb1620b2b628479327de921e050ac887d8479821e2d058a820ac14561e2b1201830ac2c56092b0bde82b341776167b0bed8576c2afa0d15059e8ca4415a9ef498f1682c546c520c2b048d859ec79820b210515878ac6c9a162b049585bac2fb60b6b0b0d8576c3ee20d150b66835444a9616d50584835a42d3a0ac51d0482db37a9329c30b3c8b9b46c520c2b0b55826ac18d6173b0b3d857ed7292096f0ba8824c4132220cedca4c330c162a0c050492a7924126209910ec88f30416420b8d0f158d9346292092b05b585bed0e121f70cf24c5d4412ddee498f168330c3ffe16d10adcb8a242e121e2504e285f14144ad28946c487dfc11fe0cff057f85bfc3e8e1e9704cb87ddc11ee081f060f8317c14be17bf0fdf85e9c191216890fb8825ac1ad60b6b0bb587dac1856162b049582cac3e56091b0b3d85fac2e36159b0bfd856ec3c3609fb7a849a3ec2f3a28810eef834843dea572374888a70c127ed7897bc485a8c2e7a7eab0abe7de262f7a0acd1fdc75e262c5a09690467b23c418b2611105178acdc642e1fd104b789a9c3e820c01181687e44b5ba0d330f99826942e261e9304c58332c40fe15ad0b818587415524c5ac6c4c7ffc3b120a890f448209c184e16270f138229c194e0aa70b538769c174e1fa704338319c14ce16670ffd87dc412d60d6b05b587dac1856162b049587cac3e76167b0bfd856ec13f6a689061a8e9adca121ea6d344c330dc2c21ea70690ba4442b4e09a704fa83534179a1e8d0b5185ef47f71d289840387624118de289840087ffdc11217810fc087e843ae20b7104038281c160e1d87042385d1c118e16c70f638571c2f8e1fc734a296d2cb6d60d13266f826ac2f3a0c2b0f5db85842c8e0d216884782263ffeeb090440832043ff60c0706838561c3f0e0b470fa382b1c138e0bc70fac8344c3c6a705f3ecfbec230e131d850b517ec27b612cce1052376c262bca881104a37ac263ffee6090fbf823fc19fe0aff0b7f87a5c132e1f77047b8207c183e0c5f052f85efc3f7e17a73fe5a1425ea131635041a8777c127ee5098690ba4434a131d8d04b17142615360ad8c284c7f05e2121ddf74848a4051211e9098b7d824ac3c562378c484eda84d1f5f1098af282575a2131ef50b1682e0cefdee9112af5b5824df06fa610ad29f90c2e260b130b1987dcc2d9660c2eb04c7d041802504af304c330c3ffecff10b0682c342e1a1f0d04468325c2d2e1d770bbb85fbc2f3e085f053f859fc12fe0b7f0bbf82e9c1a261e3518a987cec11760c2b0b15820ac17b6093b0f5d878edf0120d2111bc8577bf0134a4b11bc8577c3c5a1ef53bf782575d222c7510f1f82afc3d5e254b06178a29c10621fd10b8887e44156a1d7506818a30b9fe308010f1687ffde5e20d250452832942d4a0c170b0b85edc11de0aef0fcf8257c1abe175f066f82b7c3b0216a70689878d43eb21fc16ef8bd7c43bea169eeef8ed7c43b3e45a7065d824ac19560ba0faf8fa444fc95b5f1ed788767c92de0cc322d39558c3e7608bb055d830ac2c560b2b049d833ec3f561dfb0ed5bbbc42afabef10b5182d342aea098304376fbc619861e8d0431822d3dde30cc3053ea9bc42d461e8d7d78832d42f2209f1040869bc619860b4d0f71855d3f5e316050481b1143b5e31e15056d85b6c1856092b065d9289be5e30cc30fffba2c42ef20cf9057c85be43df20be70ff3856dc176e0cef0ff78787c123e0b1f044f8327c18e216710f918228c194e56cb0689878d551e209f505f76a3c711e20beee478c21f43b3188f1d4d8822f43f82d7710bcea3dc43e5e9f715b5087bbc3dea2b2f268567dc673421e790f5d8e22c72d18f71e3a887bd56d421eeeebb8c78b518e299b137b5825741316158b0ec585e2c3dde1713044982a4c2b2617f30bd982acc132623790f90820ac1456172b0615858ac3e5617ab0af58246c17360a5b056d858ec3e761fbb0b3d821ac2fd6171b0acd834ec14f61dbb1cb4828b4185a0b7d0646828f538e215ef613885b644e861791693882db4fbe20c2904ce85674177a47b105b4830643c2a1dcf0b5c859a43cc21ea5042c87e442f2a1f95316382954192208990f1482603a4e31e2d0bf687fb4e8b61e14e138c7cbd1b6217b905de85aa413319c718f16876f416da0b3d37ad631c7736223790f90820ac1456172b0615858ac3e5609ab048d82e6c14b60adb0f9d859ec10d6159b069d829ec3b7639690516830b416fa0c8d0426828f569628fb10ee7889244e5d8fb18f168346410b228a713539a3d51b6216d963a89c4bc4e86711b0af7831f44666159d23d8820443c2a16b90f3087a943f220bd104488ea0413c21f0558d887824605a22610be9636c63c5a1f2f0bdc82b44e2360c7d1199856742eea0b350f0a6e6c63ddefcb14cd8c7ebc18f23d96d4d8e4ac56d421d7d3506859eb63631f056558a7ac41316178b0b898564c3b26099324f3826033d630d31059887c159562d6b10fa489ac493cdd6b184c082c4c3e260c930b898224c152670ed143c85ecc15660c5537ee72ac619221ed104c087824d3ce1f12c958c7bbc1a42d4b10bcebb2c5f9631ef563a89342c565e1f2ef658ce6843d760c2b052d8e5a569630c790fd7752c63afa167b0abd830ac1656096b055d830b41a9ae91111737a2c610021e2d0fffb8b4417120c490524859243c920b670fb3876dc3f6e0b770b7b87bdc2bee17f70ffb87eb414da1e273d658344c3c6a1fc17d98827d412edfb31f998825db76631fbb5598821eb3663091b068daacc61856162b045d9289be6630cc322d387cec11760abb0b5d830ac2c560b2b0f9582c6c13360c7b067d8346c3d36087b0efd876ac2af60d5b7be885e758c6291310abe85cf42d46d131060c87d8476863e4304c187adba26308190408644c619860a7d050c87714158a09050b5187b8c3e721eb6f718c330dac620a7d0fdebd8c61432)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed304c99a3d4548a08310b889b3ecfc962eef0457821548b4e55637f94aecc564325bd70f9d822ec2d760cb505be87cf41856162b0f9582634180a096b063d833ec3d560d5b0fb8bdda41249c599c50c9f92c3f8250fd060093f2b333308010f1682c55c632179d066ebac65be320a490f2487d9c2eee08f70f7b85fdc3fee8a1904bb827d48b4e1f3b045d830ac2c56096b04cd87b6c17b61dfb068a87f05ac1250fd0b3b83535913209810ad2bf264102a1fa54ab497c6c3ee2158d5e4c7f267a9321eb6de4cc2b54be360a7d0682bebc412c60ab70afe9626d8cc1d4998579827cc2e261e93056985b2c11a60ccb347a8837c3fa217035f8c7226616260c931f3885c4c1526170305a987b4cd1ea1eb70fe8afc663f220cb8ef8cfbc642efe2dd2f78cedc64132e17970f2bba34460c1b7198f168330db6320afd0b7e87bf42dfe0bbf337fba863b6333ea325028c703d63308010bc082dc4118e1ec70fe38c185eea20d46f18cc2005da320b810bc082dc4118e1ec70fe3bbba3da33b5190b4b85ddc3f7ef519a67e8c54b6a3308015b0cac46410821e1105888265c2f2e1657053887f04b10e55eb277182c5dac1250fcd88cfb86411ee1ef72c428206c183609770615824ac19f60cbb3ac17b8663c5a0cc3347d9a8142fbaeee8db0cc78b419861d6d057e85bf43dfa1e5705d685bfc177e5939750cc27d4f1fe52ff1f7b62866abd674c315226c8662cf6df290abd648663cde166f510cc27d56831c2198fff8571c10ae15f7058f825fc18cebb691db1ad06318331fff0fdc875bb68339ee118bc7506619f636b122d379067b0320d3777248355c1462174d1464760662e9a0c2d1bbd87ceb50331e2d0661affa42ada1d6d0b7e87bf4f1fde01985c7a8067dc92b1697c54600661772fbe92af56ffa63ffe0b8351f48209c2c4e1e27045382a9c2d4e1fa706338299c3ff693e95df489d8bf7d34b0d18556efa63e760c2b041587f044f8e409b051387a9c17721ef533c164fa6124eee4975b468fa62e9a0c2d0f9d822ec19760abb0615858ac12560b2b04158266c3db60bdb049d833ec3d560d1b060d85eec3b56157b5174aaba55dd216d155b4bb92417720d370f8387a3c11ce1e0f049b8343c46f2170f0f7abbba63f827862d774c20043c5a1fff7574829243c9215f70fd6829b41aae1ea10b6e875f416fa85d110677aba67c528f68d574c20043c5a0ca50b5282c3ddc921ed706a8875d345d308010f1685a8559d20ca50b52875d411a2086ed674c20043c5a0cc30fff82c541a2a317905c4831242c920d0705b3876dc3f6e0b770b7b857dc2fee0d572c4282b741772179d0fe0831dc3dea55eb6b04943f42cee20cf04ea85ef414faf630c7b4fe2a416adf769866182c54768609850b518204418fa0ae10b9e855f376d31fff0ac7aada5d6d3ec697c546ada63ffeee490ac762da68b4e1d9ef9b4c7cec11760cbb055d830ac2c56092b0595824ec19f61e3b0bdd855ed1ad21ea10b4f635a62bca16dd0ebeb95a416f99569846685b53cad30cc30ecfafbc54de216a2fcb4c767c131a556378b4665a6198616a31a738778c5af20924f8b4c56441969b1698f168330c3ffeec69057e85bf419460aa30fe38795c175a086d0bff8599d1e520d130af285fd4177ec6691f148cb038cd33e2906169456c7982082b0f15830ac125616ab04d58296c1776167b0fbd82dac16861f710b6e98c9c1a120b7d689882493d8d31fff7234875c416e208070ae396dac1a267382f234c7ffdf0d20d13042b8ef1bf0d31fff5434bc1a4163e32e706536a1a62d2e0ba71f148c54be0d31fff4a548209c184e1627045382a9c3b4e1fa706338299c3ff64cdf0bce8569c181aa7a93ff787cec18560d4d165d69ea7d3520d273ff787cec11760cbb055d830ac2c56092b0595825ac18f61eab0675859ac2af61db90fe0a96a4a2b61f710ba6835441262521f196d828f4768609850abe9dfc418f9a5a98ac88263533521dc5049882d44681199a9858a9dec3d3537fef0f9d830ac10021e2d0415825ac1076093b0f5d85dec19f639a13ff7822ec1576162b0595877ec2af69aa90fb885d341aa21641196d85f047686168519d182a743b059aa984008330c3c0a098d6ef08c5242c8216a30be087704169a33a2e154ca4a4126182a98635859ac1856092b04b5833ec19765626e654c200411560c6b0ed087704126194a98fff85fd509523e59042b612a73dc23cc0fc54c7ffc146e17d7056b87b5c3c6e1e0704b38289c1a268f290f1a8579499be28ab44088775bfe5309ab0ed5b7ca618560b2b055d9289b5e5315890ec48289b1e531fff4394828dc3c6e09d705138344c186af6a0c394c7ffd16520c670b3387a9c1a260c3505069173b16531fff1729a4ca43d421fdec994c344c74621ea1061f8f96306531fff0fbf833fc15fe16ff0fa38231c3d2e09970fbb8207c183e0c5f052f85efc3f7e17a70feb8262472da93c90b1a820d43bbe093f7414825745cda29594a1482b143f823cc10515878ac2c56092b0b7582dac2df61f710ff8876e44206162d04618330c2d461ea3048285814119e36f704d7899349df63a17069982ccc2c7a635b0b898224c1aa2408d0691821cc131617cb0f3982c242d7a08850ad68213464fa16e2ca14cf30412dea4298415878ac1856092b052d82dacd71a0924f414c23c43b721fc11e6085f8410561e2b0615824ac18d608eb0b4d8296c2df6c7c904d7825745386295912218233c75b216bf0ac88900c1ac63a04e3e4c59e4140a0991049285fc45cda093104b78330c3d0a0b3916b485a8ba7930903528464f26d1f6179d0edc87f057b921ea10eef6f7262bcaaac91736b172411e26c7b0b3c82644140a9cc90fb08f30466ca082ae2e4d456c162a3cc10590820ac14561e2b069585cac1856162b049582cac3e5616ab04d5831ac2e76167b0afd8236c1a760b6b0b7d828ec3b7636710fb883544126263274d6487644180a0b8d069ab77842ee99ac99d618cc0c7c05aac99a34bcb243af2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bb0b1582cac3e56087b0abd8356d140a16a30682824943dea0d5704bb835342b22254b049885d4417098a05866182c8c2f7a2ce6e902c26ac3e763159051668817a7f20d3777248355c3f82cc04ee02c330c162a0a630f9e6b0163f62a818e602c2e0c3b72095d77fc859dc6dee1dd5343f88e5c2fea0af304f985c4c3d26097704c585b2c199645a720468790c2c8608bb64f087adc2c560ab7043c87a6c3b227e32f7fcc330d97f23e810f9d832ec1856092b067d85eec2dba0b7d0ebe85ef410fa16a3045b85cf410b2b3f8e5fcc55ec16560abb1f406cfe64d7e1736e9fcc5a858bf20d56f1fce37e4180e158705a3b37e42d42edf90fdc87a1bdbf367231f51bd6e39bf3a0190f83637e70bf2a0190f47824dc191e32e747b4b17e61772e0d8c2fcc7aa553f217670adb875dd44321e76d4fce87e563f23e690f7a8259b63f31ef50b5082b5c2faeb4f8d0fcf7be53df21fef0b50ab3e415addef98b4bbd4633df30d310461b73e4121a0d0d054b821fc2afe7f0d0b5082ee4ce46163f0eea8fa8d1b721fc12f4abcbe43e8208bd35cd7cbe6ec525e9505328355418160a0b0b898224c15e6158b561c773e7c9f216a11f51b33e359f30bb9776c733e7a9f21eb9661cad3e744321dd6ea7cd2814b846f5b8f27cc2e5d09f216a104b3613e62da20bb9596c6e3e63c5a1fff507c879b43d8e09ff047f8219c1a261e35282daf0e42fbda0f9840087ffd6ef2cd7906208265c10ae0c270689878d4a0b6c6b9048b6dde610021fff0bc087e042cc21d7105b88201c118e15c769449a5141a26081104d5876ac17560c2b059587cac3d760cfb055d875ec60c2d2d10efab30e42c8dad79861a87a9b9af308010f1687ffde2f208a5065282bbc10be0a5f0baf85a9c3c6a1d890689b25e54e72169ee4bcc77d512f30add6d787c5e63ffede79047b857dc3c4e1e350ec48344ca0b6eed9063b779e63ffea7b90af2b1ae43efe0cff060f87efc2f4e16bf2f85aa9e531b268fb064485a2460c29a798fb88dd0c2b75aa798aea820d4127e096f0fdcb01e4135e1fe10fe08c5e42fc2ded904159eb9414ba1f9d06158262c2b161d8b27068296c2e26089305498594c16a608330f5982bcc14161ed305598272cd1ea08310b88be765485209250f428900b80f3ffb92096b7b63ff732a450f108308416260c9304c985c4c152615930fa58272c2f16f439376a69ee7e77229010b7d824ac3c56abb90689baee662f217a6d5dcc7ffc18ce09a10fef7cee63ffeb6b9775ca0ee418ce1d891729b08630773deb94edc87a9c186a505acedcc76245ca6505b66dce88643dbd8db9a6538c5e3eb736a052c9ca2b6499fa4a05051e875f462f217210415828ac3c56172b2653830ac2c56092b0f958296c18b60a7b0b7d876ecf58e2245119998733bd730ba77b5c8577bdd731fff058f8329c3ddef6b997299416b6d731fff067f85e9c3bbe163534ed71ae63ffea7390bff8215c2bee0b1f0baf825fc3dfe0c6755b48762416b21ea9776c8575474d61fd5460ca72e379731fcd6e5cc761472e19cb98fff856fc13ea5f0b0fe087ffdbdb276293d72829743f3a098b0ac58762c9c1a1713044982a4c2ca60b53041987acc15e60a0b0f6982acc139668f50eb7820c42e226cfb0ed7be76462f217e10415a90a448060c2b04c682d355121a7398689b30e4184e1e27065385a9c174e1fa70b338569d66725b1b699c6cce7dc920926e99cc7aa42eb2e2390b84827142f8a4f1f04b5835ac16d61f6b0615858ac12561f2b040d85a6c3f76167b0acd834ec14f61e2b064d856ec13f630610fe0827d5a2723a6b1c188269ba27308550eeab7b64ec527ae504c5938342e261f9105a9820c42e226cfb0f9385c9db4720b7d0ebe9836c448a3fc711999656c10d20ab8ed1cc20043b9a16410400878b42f820bc10fba829a42b063ee0f11cfbb642baa3a6b0beab50e3f873ee4912356f0e63ffe09ff047fb30e410cdac39bd728b34b98731d890f1abbb63e8731f7f3d726d0e61a0a2ea8ea1ce00643f820d31046187ffcec52ded93d72829743f3a098b0ac58762c9c1a1713044982a4c2ca60b53041987acc3f6609730ab982bcc2fe61f4b06a9878cc2f660a0b0ba587b4c156609cb347a9023410621f27290b85c9df3b2d5d904c097a5416521e510ad28eb9c3c820b690404830242fca166937818331414b216990f2a85af43b2a15950bd18348babb308010fa0830043d2208f1521485903f3b308c304fc83014e5aa22370600829941182608d0f4885f9416c22bc30f1e87c541a461755057182d53bdb350fd06009212bddb31fff596c87b742d8e0b970b7b8787c12be0a7f0f7f857fc3efe1fa70fac8344de5b2cad90fdca486395b350030f5f62b666a4609aaf96cfb9243d1db2d98fffa6364520216fb0495878ad59b20a5f068985d7bb9b31fff0bff8344c2dfdacd9d26c8344c118e0997047b85e9c62f2e4d9f72485a3b49b31fff0ae38215c2bee0c6718bcaada331b31fff706c85ffc2ebe09ff067f8319d56d20b59610c783674ab2ee4905478243c19ce088704c782c3c59c2168f05c7834dc3b1e1ef505c18223d8eb21fc133c171d6786b22a4505898324c1326171305498564c8b1a1f4b04e585e2c811a7ae50b21b27843c85c359aaf5827d48b4eb2190f9d830ac8b1a95590bce9eb94ffd6563b3c9697a532ab3d609287e9e1ab4ab3175905c187bd544b21fb90437858b411861faf6b2c85df43efa08fd067e85f1c2cae17f705bf877fc15fe0a67339187cfc3baab6590610930942f3a470cdb2cd13d4e4d5d65984c3b69642d2e17770fdf859fc2efe921905d3769663d6e176f0f93ac96411fe09971f51919eb64b315e7490c826fc13ea477ed12ceb1642ee20bb705778307c123e0c9f0fe09342b58b3f85906138789c2d4e0ba70bd38219c14ce16670403aefa4ae3df8598400878b4162a9999045285a94188e1617042f8297c1abe0cdf056f876042f5a0c6d0ecfb16642f3a7ae504c58762c2f16171305498564c16a6) (ReplayFast.packedGroup 6 0x1fc16b328330c162a09310b88876442e4e9d6504e682f8c1a121f7104b587dac18561f2b0b55857ac123615fb04fd823842d468365394b888db06cb173d04b1824642c060c28ceb2c20054aca1d850fb8825ac1ad60c2b0b15822ac3e76e164d2b2f65943e760c2b04b58d32c3ee1d96584008330c3f9a1e8d0b51833ec15f60c2b0b15822adc2cb0d3b0ed085f0518c981658661831ac2cd60c2b0495825ac19f60cbb0fb885d357971b6659cb887f33accb0909061887dc412d60c2b66546199768cafa658fb8825ac1ad60b6b0615858ac12560c6b0acd878ada4cb0c9b0f93820042ea209310ec88590419b20bc10b9c671962cfa1fbd5c886b196139a0975065a631963f9a17350eba6d1961aa2174d72326519708ca0930f232e11941262377b063561196100232db0615822ac3e761da10fe685f042e6a0b090eba8f18c3dd590658fff827fc11fe1e350433601963c5a1fff41d2859b43cda096d0f6e82b1c3d8e1d970bcb82bdc2c3e1e5f063f827fc11fe08670689876246382167b0615820ad274a098f77248f304186d93a58b509416c186eec250bef60e97bd4a1e256944a16942dfe0997047b8307c14be1fbf0bd3a2294d1f628e3064485a2534f185a58fff876242b12af2904138589c114e0aa70b538769c18ce0a670b3387fed6672505b0f5387bd41772a738ef52ecf159e4a88a54f92b0295a14a0d134552b1a94176e0aef500c8243b8d4bdaa575528585da54a16a6ed52c7d9da54a1e26f552e806527d20ce7695262a962eee085f500c82a3ba54b08015c52bf2941482be450f50afc93f94b08010f16b1294114a0ca50b5285eb418da94a50bfabe5a5238994a58bfaab0155a8a8b68e252ef9147cb20a0d5f926e297e14a8f69772482c3d7c8a53f55f9262297c9b280a4f852c34dddc920d56e852c20042f021f81500c8221b814b1fff7f926029611ee9f44ff92c57dd0e89bf25863ba80642e1d9f258f16855b43adae018e792c7aa5564a0d250fc38311c182e16170bdb823bc3f3e0cdf056f85a9c2d42f3c50f6b6ac9610021fff789285e043f421d7105b88201c140e0b070ec38211c2e8e08c70b638571c3f8e5b6b0689826ac3b560bab061582cac3e561ebb067d82aec3af630616968877d42c8eec250b508781be24b1fff4fe2a2095a44a082706138589c3c4e08a7065382a9c3b4e0ba70fd38319c2cce1ffb282d87a9d644a27c70415878ac2e560c2b049587cac3e76167b0b7d876ec60c217f569686c897d84a0a26e912c7ffda84a0bc7052b82fdc3e3e08df0ebf857fd584a17fef612c5b458bf1ac258b50878dd684a15e562fc6d09613420c3eea12f0864a0b6be4504ef8291c10ee16ef0f0b820fc153e09170b50bcf1413ad8825857f85bfc3e8e1e9704cb87ddc103e0c5f0bdf85e9c2d42f3c50feb67f165202dcd90b7d824ac3c5697c504cb823ddd77197c58fff8344c17fe09c70fcb8215c13ee0d1f05af879fc18ce16a1051bbcf161772cd78d9e2c20043ffe0cf57fa2a93155b8a0a410b83857dc3fee1e270689b93135b8b1fff4ae28319c2d420a370f7aaaee32b8b08010f168344dfd8a08a506528311c2c2e0aef042f82b7c2d4eb1c544bc85a7b638b16a10f7a87b5b238b1f7104b5830ac3e764e470ecf7fb17758a1d7105b88201c3f8e5b6b04d5876ac17560c2b059587cac3d760cfb055d875ec60c2d2d0dd62fb314104e0c270b138229c194e0aa705d387e9c14ce16670ffd9416c3d4e1ef50513825e41706bbe93ff77b3161986e4c5065182a8c3cae16a10f1b87bd51821e4c5df22b8513498b16ff0fa38231c3d2e09970fbb823dc103e0c5f052f85efc2f4e16a10feba03145202e909567c8777b018b1ef55b5c7fd176a8aef45726ca7d170652168ef7a2e1d141a26e74506238585c15de085f6da285a9bce8ba01904938221d9a8987458fff85ffc2ebebb68eda2c20043c5acd450452832942d4a0adf0bd6831b4161eee490f6bbe5a516d21f3b0615825ac3ee2ac0556a2c75e5e6d1cd45d00c82e3d7c8a8944daa2c20043ffe0a410b83823dc2bee1ff70f13834dc1a26be457724831dc3d420d56c4a2e8064151e090f0b878339ca7e9e145a82dbbae5bd720917063bb36e37c8b15e56b2285de42fce1db70bf7ad91540321e0edb22d919d6831d645ed228285c3f6e0cef0bcfae9154432159edd22e80641a1dda45fe2282a0418220b6705f38325d048a16a10f3387bd4177267230fe09e793048ba01904737f11610021e2d71fc82e2418920a490b24879241a0e1f6705db82ddc2eee16f70bfb87eb414daa205067ab22142ceeb6850b9bbe615580ae0450fb896b6c12d5e045e022830ada409c045842d831ec19f675b1066182c5411760cbb055d85aec2c56092b059587cac3d36175b0f1d821ec2f7608fb0ed5855ec1ab617a54cb482c8c1a0a158d0492a8e143dea0d56d1c2c7f042d420d374282ad6147f8e0c030abe82df4156e0c7d0bcea16136b0b1f43051cb70c42f3a0ab705c2a16161372d910fcc2c2c543d72e90504bc875e57662ff29590c825dcaac645a7045d832ec2c56092b0f5585d6c2f7617a50b6e82df47f8edc050f5a85644419db685e54287ae42d8a1dc57482825e536620c190fb0825dc8b4e1f3b0615a6c13950b0cc35602a62143ee2096b06b587dac1856162b0f95826ac12360a5b0f9d859ec2e360a7b04fd830b5a5a2ee310408a12142afa15e3063e612161986173d040c8e5042d4598858fb08781536620c18e442e0aa5560af7055602abc143ee21f610f028306412360d1b0615858ac19f608bb2b136bc1612d60c2b0f9d8ba03ee0b1eb90b6287715d20a09791f40a6cc43e760c19061587d85360b096b720c87dc3560b0cc3058aaa4143d72252f5d98ac8641a9ad2054502830b4185608bb065d833ec2c56092b0b5185d6c3c7617bb0ac685e95d20a09790ebca14162dba0b7d1fe3825dc2b221eb4f482f30e41aada905d602894bc19860b156902830ac12d6085b0f6d82f6c19f60d152b13822ec1576))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xaff0b7f87d1c118e1e970fbb8207c18be0a5f0bdf85e9cff9688a55b5c87aa5a0ab16a1482ac7f5c17721ef55c7c701563ffefee570caaf655d72a8b950fe2a019520cad79560f2825fd4f29d795d2ca8289cb636fc38d3cac7ffd83ca15f7058fa6e551b2a0a36cdcae306556d1eb958fff85d7d83ca16a6c5caf8e543c4e0ca705d38219d1329e3958fffb07942bee0b1f04ffbc6537b2b1fff0bffb07942ccded9586338299c3ff69094c6cac7ffc2b7e1fff0eb7821e4778e8194d2cac7ffc3c4e0ca70b5382e9c10ce0c670b338344c4cd68995c0ca8569be32b1fff60f2825fd032a15bef0cac7ffc10aec1e50613606563ffed49560f282ffc138e1f9704fb8347c16be1e7f6d4a828dd56d20bb90f5482d6571f280650f7a8b94bb52bea951714831abd52b3cc10415828ac3c560c2b0b15824ac16b6163b0f9d85bac16d616fb4f70828d5592a8d150fb86b2561986174d06a887f35b9720b08ea4ac330c3ffe08270b138229c154e1da706338299c3ff690954f8abc85460c21dbb0f9585cac4f8d90958513acce417721ea90bacae3e500ca1ef556bc67c57142a17594032830d52e2a0c6b0615820ac4f8d971593e3820ac14561e2b069585cac1856162b049582cac3e5616ab040d8246c2d361f9b052d82d6c2c761f3b0b3d85fec16d6161b0b7d82a6c3b769915468ac26342b221fcd049882d3419860b150b51ab19412ea17a50b0182ad3322b0cc3058a87dc411c2d1150ec2834256cc9d115866182495ac2afe150b5185d346e15fe15866182c8c65460b050681876443f9209310f1c8254415b1d6158f168330c120a16a30666ba8542fc6097d059e87fa4c6d5ea158f16856f476169c64c50ac330de42b0927680aa0e95dbca1ec505e2835641646e5e504c6aa055c82a082b0f15830ac12561f3b05b5830b4199a1f70f20af105449521ea6e20ac57948b4e0b4d0f9d830ac12d6e1e50fb86a05618d6166b0615824ac64823af2e80ac30d43d4e9ee50f6282f141ab2c7e504c685645cfca0c2b0415a5f9414d6162b0f55833ad43c997e5e15482003cfcb16ab0475a66a38fcbfbe50ba6be993f7cbe3e575f287dc41aa2e464f5f2c25ac1ad60b6b0615858ac12560c6b0acdb4993c7cb082b0f15830ac12560c6b05b587dc43d8a91e4f6f2c330d074a1ec505e283565cbca1e8d6a0c85a8bcbcb0a2d0f9d822ec19760c2b0b15824ac1056096b0f55833ac2cd624a950f287dc523cb174d70f2c354528c9a1e58ac8a66a383cb1f590f1aa0193fdcb5b4b34a2a0193bdcb6945046367b96e23a1db90ad3b7d94131a15917972820041986cca97172830ac3b820cfb0498859ac12561e5b065d8249568721fccf972c2b1585ca093105a8b8b96100226d1665470b9619860b150635829ac2cd61e6b0615858ac12560b2b0f8d8266c19f61eab067585d6c3c761dfb0f2d832ec155617f14cd487f343b42848505f185a8da7920963066c8580c2f4af1690f3a8b49c3e4ddf65c33282b1502ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd5557caa75d5774aadb557daa87aa536aa1e256d2a7ed57c32a0996ddaae955411eddb55deca85bfb36abc35560f2858d415fe1f470f4b87ddc103e0c5f0bdfb41543bbdc3558fff82ffc138e1f9704fb8347c16be1e7f067f8b94df2aa17f5572a755563ffeab691094a3da34aab1fff0afbb07943c4df9558fffae95568aa16250689a019417fe09c70fcb827dc2bee0d1f058f82d7c3cfe097f04ff8319c5ca6ae550b68a36535cab1fff051bbf0e417721ef50f54ae3e32cabba550f12828943b1280650433b695374abeb95052f769563ffee2555eca876242b12306b04138589c114e0aa776ca7895615fe16ff0fa387a5c3eee081f062f85efc2f4e88a55b5c826243d529054da2af015411fe) (ReplayFast.packedGroup 2 0x109aa0a250b128b384ff96b4550f54bb924ce3e1fff426a828942c4a2ce13fe5ad1543d52ee4960f28a22b09ab80654832b7b943ffedb557daab7d54104e1627045382a9c3b4e17a706338299c3ff696557caa85fd52129df55edaaaed55f6aad7554452a595583ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 15] (by decide)), ⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), ⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)), ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 0 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩, ⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩, ⟨(m.bitC 3 1 3 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩, ⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩, ⟨(m.bitC 27 1 0 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 26 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 1 41 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 1 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 54, 65, 77, 84, 96, 121, 132, 137, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 137 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h54, h65, h77, h84, h96, h121, h132, h137, h142, h155, h193, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b48 b60 b66 b68 b71 b77 b96 b107
