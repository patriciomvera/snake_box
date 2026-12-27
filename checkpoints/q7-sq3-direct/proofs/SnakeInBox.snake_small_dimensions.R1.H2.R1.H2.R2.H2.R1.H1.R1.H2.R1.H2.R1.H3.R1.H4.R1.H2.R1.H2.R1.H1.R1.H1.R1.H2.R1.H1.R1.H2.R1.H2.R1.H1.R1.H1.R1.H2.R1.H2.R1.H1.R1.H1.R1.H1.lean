import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 78624276406403) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (.fork (leaf 42334217707533) (leaf 42334217805837)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (leaf 1171471))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (.fork (leaf 48932092846103) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 33537051025421)) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (.fork (leaf 106113677893785) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 88859811084653856798556166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 92919941079177) (leaf 128104447402121)))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59926403964941)))) (.fork (.fork (leaf 59927477723173) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362575929) (leaf 4362543153))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55531042054213)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 57730333745161)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 114912455614601) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (leaf 130306960662733))) (.fork (.fork (leaf 130306155323533) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 131405666967695) (leaf 139639713815582235803861190))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594038632592))) (.fork (.fork (leaf 1744981) (leaf 48933972254741)) (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 135804116164807)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (leaf 1843297)) (.fork (leaf 53332690018385) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 108203214782563847118569510) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 2023543) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323383) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4276551))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4325727) (.fork (leaf 4227425) (leaf 4260193)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (leaf 4227437))) (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4309359) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4358513))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (leaf 4456839))) (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (leaf 4456863)) (.fork (leaf 4456865) (.fork (leaf 4424101) (leaf 4440485)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (leaf 4506029))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 4555189) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4424133) (leaf 4506053))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (leaf 4456911))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (leaf 4538839))) (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (leaf 4407783))) (.fork (.fork (leaf 4456935) (leaf 4473319)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (leaf 4489727))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (leaf 1597451))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 745483)) (.fork (leaf 1794059) (leaf 1138779))) (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (leaf 1597475))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 13825064995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 14698250284)) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1458257804c202d810d0110dc0499432b3145c90e0854102a281518151c0a8f074f81d441dbc077003cc01e680faa07d607db03ef81f7e04a6065f11bd50b88e66a90d687a303d40145809851e1a08028499640da104808280448025601d140e92075003aa01d6c0ec00761028b013080b6043404437121501d5cc5474815481c858f1207c1d1c8abf42a002e7c09d00abf42f1b145c73be8c2f241083abd0eb08b0f24188d4200e9685182372816650b6838310b4701600171e84f542fb21ae91aee84e4033a819e08cca1d320bc6c51702da05a3852d28b8f42c001ae91aec85f6433a833b80c0006b6035c8d3dca9441d618a2ee7320912087f2315456a82744744a409a1d4c0f3607d407e781fb00a2c05b0751b05e2432ab145c900a85ea02f5818d40cb40ebe028b013080b604340443743dfa3f0814580b6004c223c891fe58a2e0e8f03b201d981e5e07a18a854340443711fc50ea4077103e981f988c643c3e8fcc47ed23f531aae1a05145c1d7e38a90ead47e843ef46f6a3c6a3bfe3ce411940e880edf077b918c83b1d1f6d0e88076603b983bdc0f031e62157e85e3432b215008f608638031c819841d7e0eff07a781f780fd607fd02f881458098405b021a02e78d10dc05c41486813a00802c7444617899d90e708e76473ba1b800dca0dce06df837b80e000705037b024b94eb0092f424235ac828b11ead0f4204c202d846f7a3cd91e588f4884c202d810d0110dd1aae0b60479c426110d0110dc474503ab31e49ad84130a3c7c17400eb40fce028b0130a3c85145c0ea407d303f33aa382e246f585afc54882d810b6d10dd1bda8a2e05b01d4690b6d8c64086e078fc3db8200a178d098c04ca0265813340e90074a03b283b380f32079c03d2013a08ec292bc055fa16c08680b8ec4437017108ed48adf23b6118bc3c1c30bc641413d209e487024382a1b800dca0dee037a918c862901e0e0f3c8b5f1ad98d6c18a8e85c402e284af06b94079161a02e9046b9227574437019d10cec8cef5b1c019d419dc06781af28367c0d7a068d036c8f70d0be5145dc54d1bec8dfc473f075701fce3024100509328abf628b82d7c6b6635b062a0a17100b8a471a4225811340ec243405d208d7244eaeb119033a219d919de874b5b1c019d419dc0678028c0d7941b3e06bd034681b640e9886334b018fd80c8451c611ffd1b320bc68656637b218e00c72290d1d208d724303cb73807f72c4640de686f443da21fe96c7006e003710d7940dd406e806fb01ef96e8029166e7b0faf637ca2d7dad9c1f8516beea361f5e8b5f8d4b0e8f85c145178dcd0499628b813a08daa8465025481d100ecc0edf03b983bdc0b60463223542144c87bf0b6e0bc6c517038e21c791c7c86e00372837380e5a073c073b01c18212404f55cd4854dc329d1b310a820e9f076f01e600faa0fb602d8118ca352d145c715246b84adfa16c08a2e46c242e803f7d751f14fa8a2e051621a0314b48ad646b0628b81d680eacba8f8a914517028b016c08680c6ab2296915ac8d5e457687bf451703ad01d5970c715220eb207a103f3434f824cb145c09550eae09328abf432b215140a8c0a8f03a881dc00fac0fbf0253032f81e1c85401cd3a17108ce4860c028b118c008028abf628b919d00fb08c2f0adfa3ebd0e5a872e472fa17140dc006e206e70373c0e1a06e617b8a2b7c623207ac43ecad8e06e8035e5020b23db9117e9a3a185e3a411f5f0abf628b919190b3c05161cd3ae9041f5ec630232c01eb10a3033f98cc506c306d781b45666d145c0fb2ac995befa16000b020595228b8e54c2822e4aa0c4207d9628b813a06a108454232502e3d72a60b0f1cb021ae91aecb51a71e70655631aad4850a92d4960fb0c63607d7a1458734e85c51ae4918c08a2e311903d621f656c7035e50a07106407b74223e319c2afd8a2ef6ea8a2f0492091204e88c5f086e85b7451722bd115d48b88456d42e201261157e8a7f028b09a4885b6af2744370122c123c12cd4437818300ce886764677a19d419dc0678067f81ae01afc0695069f01a940d1a069a06b70128d0b38096f22ec0ea348c060eae03f981dd80fe0ea3a08028abf42f1a19598bd28639031d01e044cec87fa5789a1ce11cec8b0f17b381b800dca458b037881ca00e0a07be42e1228bc2ac613600911049942f1b145c87b684ac03ac25a38161e296a14b4a3abd0b002f670cfa817d98b1642750e99040142f12178d8a2e04ca026581e900f52079e43d02b1ad09e88b0f14b50155829f88f3e62c581918689a14ba09328abf425681d440ee0079a03eb03efc1f5e8a7f061781261157ec517028b09a4885b6af275cd3a21b8259a85c4033a219d919de86750677019e00fb28cff035c035f81a7c068d034d035b8161e04a342ce116590ae00a2f1c8c03db938a08aaf8b17451722c1a16785ece458b07b72d16c6eec312b43d6215e97e04178908bc0462422a027b869b6050b43019528a28b871415dfab45b1acc83db90f808aaf02a4abcea2a422e388a8807d5734f451702b981d500ee6079c03ea83f380fd63aa08ac1456a428b38ec8747b8a8a2b0a11200e880753075f81d590a2c451722a538a98274455fa28bc55ca28b915610ae6075403b983f380fd6e2d20a2c3a8d22a4b15450e8a12bc22a539df855fb145c8a968465077b03bfdda34ad9dc76c21ba1a043ab9c65c2c788a7c4541229fa13180f38d6c20f44e282171c07830274453a83d081f983b6043240f19452d229b22e381d1d14920bc4c5172294215cc0bd8075203aa01dcc1f9cfed61d3c0edf03ea01f680a2ccdc60800c5254204b5b09c5435b0855fb145c171c0746078f81e200f040f0f03c301d8c0f1a0a7f028b373182f1a19590be405f3030c018640c34061b0331819900eba075e03be81df80f4a0fb703f483fd81ffe05b0028b0130889f48b1e2190221b80880078e481543ff83f8a2afd89d8af27430610b01297c12cd4437093f90ce886764677a29fe26dc2afd0f1c854005cf90b0110dc44e3496a252fa200430bc8826a4fe43fc312d50d8686c44362a19d419dc0678067f81ae01b3e0cfe069f036f80d1a069a06b701b640b384435424c22afd0bc48655431881884187e061e03d9227b80cb89528428c0180c0c042b3603de24fd00fa08aae0338217686f7c128e0bc4c4a246bf235fd0d8286750677019e80d6c06b9034101b480b3844354310830fc0c3c05ed4301c45aa23ba19d10cec8cef433a833b80cf006ab035c0367c1a7c0dbe034681a681adc06d902ce110d509308abf42f1219550c620621061f818780f6489ee032e217b50a3006031f098acd81f1c87bc49fa01f41155c0a6e0e2aa15990bb464a20b680400455fa178968a044494310830fc0c3c07b242f6a14607c260f8e622b233fd0d008675067701ad86e948690035801ae40b38045302a50440127de12ca0930867e1ba526f85bdfc100108028b0f1b9c0c4ad0b020416421301210081cb17202288cdf0231510fc882e4433431921b610db48cee033d01af41adf10a219fe86804341a19d419dc0cf7035b01ae40da6059c11cd8d36ca9441955882e06326215219d40d740b8f1a6c84aec2f041ad80d78059c020021005161e37381895a1604082c842602072aa9908a206b94231233b838000d762c7f06d1433c035dc171e51d288142d736207816d2204c19550d8686c5433a819e165d4b3156b9d100d0cea0daf16b9ab3492af0b6ae0d74377145c7acd296da37718200a2afd0fe2b5b31ad8217144eaeb5c903c72171074820674433b233bd27043738033a833b80cf007b25b1c01fe11b3e06bd034681b640a3035e50319af84c0f78be1b321143d8027410e0d08810f3a09d04383422043c78200a178d15dc0aef02bc81dc80ee807d403f401fb1d3fc1261878e8465025003bd81dfc42c60ec50499455fa9d5d0ce886764677a33d90cea0cee033c033dc1afc0d9f035e81a340db20d8e21d5212a81dbe07800b628cba914fe2ccd089a81710281c2ccf2a9d0499455fa1959871016c51975218cd0b8805c521c5a17480ba605d403ed04af00f1aaccd089a8d6ec1eee87b14c8421fd11fde9603206103e7d14dc1c9043e3215c56bb42afd66e20a7f6cb307fe147ca3c792b4c060c5f15437e21bda1e000fd838a90fe5046503b90e2a43bac10050bc6c372457702bbc0af2077403ea01fa1d3fc100509328abf61aaa233c08d0046a025501dd9185e0a7f055fa178d0b9a168e0dcb899740bec99f521ad216280ce605c250351b9082f1a17d933ea058a1bb0963ea1a9a1f69ba142afd14fe385d03f83db5824c21de81dee0fcf07fb01ff40938093f082ea35f90cea0674034589d5c70ba40b609308abf6190217400eb2075b03bd03bdc0f4207a307db01f981f9e0ff603fe01ff40938093f082ea35f90cea068b0361829fc864c278c0f1943234b6282e39975440b570baaa8655d50400424c30be50812040a022401d100e900e9f03a981d680eba0ebe075f82038093c3010467fa1a050d048683433a819e00cf40cf7035881af00d8606b5036081b4c85f40756455fa172814fe385d5543212d8b629045a170a18d40ec0078003d403ef80fd807fe07ff8a3e50c180abf453f90b981e3cc2e703f92aba9c2ec2e38f1450b8d163c05cc796f07f24447b85da16da13180e92076403b303cbdc5250b5d1dbe07da027437428200212618580840c023281d140eca0ede03b903bd80efa0eff02020126c85880762427402afd14fcf6d6157e84891edb2e1e90a4cff007f7812bc0200a126584288413020a0112c0898044d0255812b00ebc076102da0fe9884dcc2a343060b67109e22f270d628ff300e96b6381fbc8d7943a64178d6738429307572d6c174821da91ad983abd358a363803ac21d2d2d1c35e51b79074c820021261157e85e344478e0c41d1ca6920251a1a2d0d1a8675033c033fc1afc0cef0231a119173540eaf4b1c811500eb0840e43a5a5a3808ba051803a6309d1d81c1391dc7c135809e684e203a722efd0a70e83208008498455fa178d849a84891793a9a480c181da90251ace701d5c868b4346ae0c40cea0678067f833bc2d1c04634232309381d5e9639022a010390e96845d028c0e6a6110c74dc3ac42afd8462860c16ce218582b7e9ac51fe601cb50e5c8e5e43a5ad8e01d5e8758437001b880dc835e5073f81d080e7c074c5b6daeaa021240bb7062f1900855fa178d6738421e07572d6c174821da90d6281d2d6c70168e0afb01460735235e502fb213d509c81d3209308b1e1cefae74c1d5e99851fe62ec8c3a48bfdb8257420f42e20e3b0751a39a77da105e3432b306f90be805f5031c018e40c740661033101e040b6841f75f8c275d90c182f27078fa1fe92ac2848202ee01b85287a170683bc860c06178bc9c358a3fcc03f9a3c7d0f688fee43fd307116e7036380379a1bd16bca400d437001b880f7c895e037501ba06e80dcf608028abf432921ce11cec8e77437001b941b9c0728038281c780dec41c403f9b0715330a3fcc43fd2ec8c0f688518027aa50a10b12bf9683803fba6b608b8e078faa434c0f415f86ee6166e093286566083a12b40a8a0546054702a3c0ee0079a03eb01f70094c0cbe0200a2afd0b68399a60bf22e3874821da9078721f61358a07d943d62d8e00a3035e507b7306302ac24190430b056fd0e5a872e437001b881b9e06eb1ba0010595e9e04846e7315a74a6b81c0972ea53120bc68dbf4370a1b990dc006e206e701cc00e1a0e5f0adf8db940bec84e4660d049842f1a18c01f5e8c2f20ae2223c2cc88f0e46dfa1b994d2406e006e70128d0e10071c039b01ce01cbe068b57e8819d419fe0464444f105740fb0845403d62140d0a0085fd0c4d1d4a0fb30498609d83c394d2404a34345a1a350cea0678067f833bc08c6846460a3810015dfa9c5042280d16c081c845d1edd0400455fa16782c72045403eca10390f588b0f022e814606eec3dba09308abf424490495330a3fcc43ecaec8c0f58851819fc8df7d0af4412802322114c0946868b433a9901824c233fd220e1a020fb08abf43eca71410b62071c438ea1c791c7c86e0037101b941b9c072d06ff839d80e0c39812085813d515be057018042194d0ca886426b570abf42f1ab2450ae265d20932865642da102ed0ba405d302ea017540ef807a403f403fdc129c04a802741039d7f989da903f82f55070ba9664422203fbd0dc286e2037901ca4161e05c045bfa193424441fd181ae9da903f82f55070ba857e0b32222381b7e86e006ef81c980b7485b9432208f7855fabc9c358a078d43d8a3fbd7aa885181b1c0d7947d040f7760610569d0e0686e20374039386e802fd317a7b7d7830b056fd0e5a86e006e78dd005e9ede9e080285e3603521328099604cc076701e9808200bdf1c7622afd0c60409342cf066147f98bb23030601e450a3004f3438121c0d0e0a86e0037101b940e7806ee0384839b81cec1092032a219000c4c12824280a154822d43cf98116af2745c7018300f3ca6770ea507a083c1b01c00f3c9da90d6281e810f22b6381af2900350f26895e1d28886500cac846342322116c113c21f845dfa18700c4a06344332a367d0cd45c56157e8c2f04478f67109e884c364153a8d0274010050932c03c4467811a008d2046a03bf0207c082204a404a78fa9480aa8489024aa125937da9da935c3049843b1abc9d4d20060c0ed48128d673807764345a1a350cea0678067f833bc08c6c0421da4275283bcc10012c72040e422e86e5c4cbaeb9608008401424c2178d0cacc00e42448bc9d4d201da90251aedf10d16868d5ad7219d40cf00618030c8186c49fc8cff06cf833bc2c720463423221039764607f8422d81174113c042603d921ef1281c13ff0587810592cc80581026a8c4ad250494030e3b400c7b6b35cb09310498455fa178d0cac8618030c8186c0f1cbfe11dbe2d6c174821da903faa6b140ff087b25b1c014606bca07bc5ae5a1005157e895e10ca0118d08c8845b044f04ffc2ac23fe5020b2bd2c281684e302c7015b4878cdd0109aa06e9485b9282858f0b5cd7fb82fbe42299c489fe50b8f82298152808c8a594467fa1a0108e00675067701ad80d2006b0035c8167069b6500a6f143385604b0498435d235dd0cea0678034581a04094684644229ad73824c225bc09343fb442b981d500ee6079c03ea83f380fd207eb75470401424cafd3d08260414022581130089a04ab025601d780ec23fa61f66bfa382e20d6c00b9a3aba0b683d985fb6afe541d5c84e806178223c67380e8e5793afe59330afd4673543abe157e85e34ed48d6ec6b661ac50757ad8e00eb0874b5af2814600e98bf790b470db910e7886e0039801ce01cfe36e50dc82eaa00bec856a027201635dc9c2afd2b7e84f004ef81cb50e5c86e0037101c200e1a050045670a1e855fafd693b5235bb1ad986b141d1cb63803a5ad7940a30074c4b0181d3914dc074d454f813505afa14021d5c84e806178e77d673839d44cc28fd445e4ea5d6767c3b23762d05e3432b2fc1d0be805f5031c018e418ec06600330819880f023f411f66bf3e82e20d6c00b9a1fce09328abf42da0f6617e303f2503f9a30bc4cec8738439ca39dd0dc006e206e7037b80e2206f602572fc981e3e853a03e4215414a9ca434942c12656b609da91d2082e38358a0fee478fa1ed1521a181e4379ade0837a475d90c180c2f0d628bc9c0fe6b28a43da23c7d74820442022285585521a0fee54a92fb286dfc12650cacbe021d468fb490a8a0546054701dc00fb839a742e20fb34157ebed742e2876a474820b8e0d6283c397b30b63803d62d7940a300f6e5f6fa55851b7e86e1437001b880e200716148481f2914dc07c0423c2c788b0181f2914dc07c0423c06f756efaaa9c0e210faf4617816d07b30b97d52eb3ece42e20d6c00b94e32e7d9885367b6905b41f64bdb49bc1a9168200a12657d4688cf0234011a408d404aa03bf0207c082204a41f528faa80ec6af27429d014e00c181da903b5a1db50eec85e354b805a38372e064d1339214d10b006b1e09120496424aa6b853b52a51a0de6aa9c2f810499455fa19597cb885d202e9817501fee04e81f3901e357aa8b5b04ed48e904358a363803fa23fbd0f62b5e507bbafa082c060f9f453701f190c880478054f8135016eca9770a5105e34ab0a11141b7e86e1437321b800dc40dce039301ca41cbe2fd317a7817d90c962dfe0bc6af27429d014e00c181da903e323e7d0fe0b8c34322059911b7e86e64370037380e4c0738072f816e50ca485802fdd05e3432b2f8150c300619030d82afd09d03e4303c72bc9d0a7405380306076a449fc8f8e43e82edf1330a06441d9181ec90a302af670c304891f1622c78185e088f0e73a66147c7207b25d919026855fa13e80a303e1307c7229b80fa0864d02428b5c052601244427284f58200a2afd0fe2b5b04ed48c464748207b243faad8e00ff085181af281ef17c1837381f0983e3914dc07d05bb7a13885ae0058e0a3d84f2855fa2a7c0c880478026a014a152f8403a2ac284420222836fd52a486e0022c12469f01813a1b98c13a1ad741005157e85e342650132c099804cd076701e680f4807a61c76217100b683def5d2081e797b688a7f7b7f0f3e5eda22afd0a6c3dbf03cf22e383b52311903c1a1e450f40b638028c0d7940f26ba511ee781e5514dc0f2e43268156c0a648715471721b800dc80e7f03870db6d18bc287e09328abf454f811e037baa94b038821c490dc006e406f7037ddbbf4ca2d14dc07954322375f86178f6700f06853a029c259f83e0273010ae20adf39bf0a7f1ad7373182da0f6950b880b9e135403c380f10078d03c103c781e3e0e8e03b181e0c0f1ce2d27b4287a503f483ffdebf4f661098c079c03d40f64dc7641265185e088f0b2984f49ec7a1e600faa0fbe1cd3a5d50775205665ebe3d528200a178d7b048573057702bbc0af2075503ba01e6c0fd007ec03f6ba7f9e8521e881f9c07fe1eaba9aa1171c0400424c219552ea83ba91e5ea159919fe86804340a1a090d06bc0442a5819d419dc0678033d033dc195c3bf3034a01a640d3c06cd036b036bc0d0a0689036081b4c177e84ba1de1a247d080411ce2ea83ba91ea9056683f8273b1c61c19557a6e8cae0667815347a828681434121a0d0cf0067a067b835dc0d8206d302f0af2d831a4126108c6976b04bb82efd0d82867a036908e6c67b218ca08008498432aaf01008c684644bb5825dc08bc045c0a4605235316a8bbf5bc9819d40cf00d7f4951019d00d160694069f81a900d860daf035181a9819dc2cd60207219710cfa0d4f020e0f4496e94f2020bc4865558faa18cd0c6885e4033582fd968d41261157e85e3432b2f2e10c6a0638031c818e818ec076103c083d3c0fd60bde0baa0eea40acc85481e6403c7d0a8039e354868f398780804634bb5825dc316a8bbf433c04a881aee0b8f4ed4b6388200a12650a96054d03e421ed108f00a4e438821c450e248713438a21b800dc406e40372837381b7e0dee037a037dc0e360e4f02572727916eea9160940810842c2c2afd5e4e860c1e5eaf0110a96054d03e421ed10a7c04d4495304984231a5dac12ee3ba577e73c0d796b2ca62c591da9171f0498432aa5d50775205665e2c2183078d604634232225dc08bc045c05dfa35f91afe86c1433a833b80cf40674034581a501a7e06a4036181b341b5e068506a781b4868963c741c540f230791a12a2054f2e1b4199eeff2790a2afe157e865542a5815240cb8b74a1e4021d500ee60f0f57d0863d03f0410010bc486554dab8103909d005ed420e02fbc0bf006324335b44982f1219550bd405eb02f282f3c195e06580dab9e178340a1a090cf0067a06bb81b040bc28b8f458f0f1710ec007800ad303c793bd458b2715035c943aa01dcdd51c195551f229741c540f0f8789a86835e02233dc199e06d30c690498432aa118d08c8897705dfa35fd0d828cee033d0353c0da406344667813f454f412610bc4865542a581524780804634232225dc08bc0bbf46bf235fd0d8086c1433a833b80cf0067a033a01a2c0d280d3f0352036bc0d0a06b503690197168960633431a219ac0c523c160c7e217980bf80bf6027434498200217892ed68b3e02ba81d500ee6059205c7b8b4935422e3877fe860c147c8e2a05e4e875403b9baa0867fa1a090cea067a096c948a9dcc216787768efee47365eda2ea83ba902b32efcc419cbbe3434121768a45c12610970097705dfa35fd0d8086c14677019e00cf40685034481a08123e846450048473820021261419c8cff434021a050d048683433a833b80cf0067a067b81a500d32069e036681b581b5e0685034481b040da60bbf425d0247d08e684020202810187786bbb80fe50655432e213a0199e2bd911cd818c913dc0c8e03162d688c0342afd1f1e87f9429f2ab2824c25d50775205665dd2a152c0a92097716e4219d477504b6675f812620fe487b3576f87f9824c25d50177e856646bfa1b050a920cee033d019f40d042cf456e30464824caeded094804a51d503b8d83170182d0a24969b0e6b05e35d8005f69dc5a3d39c4fc2afd0bc486555dbfa31b818de07f243fb2ed682cce07d1429e358282740edf12578d60a76e62afe157ebb721c540ed5c0fc007760757013a014feea3a09328abf42f1219550bd405eb0637031bc0ec0078003fb212b91bdc86f94370037380e700e7e08490bd5d0a7807d1423f0607d0d488675067f976b824ca2afd71503b1d1da6a1d500ee607c14257214f949e4bc9d766c04e81da42ed14be9c2afd1dde0a7f6b1119851d918ecf8153c8d4f467701a00bb5c30fc4736176b4a94233fd0d008675067735148200a1265157e844b022683abd0e9aa9260be9a66140a7c05481d9181d2d762c84d4028c0199873ee14020bc49257031081150473614946af33aff43aa03abd5e4e97d342a581524157e8a7f03ac25a38757205e242f1a19550d32069e0361836bc6e9409ee032e217b56f160bee03a6267d40bec84e40317167e9d7c812615cde8976025e056bd067417890caa856002a58152475a42f2757e2219d40d32069e0361836bc6e9409ee02f6a19716f160bee095e01005093285e34b47054d833ea05f642572162808d0046a03b4a170909c8072843bca1b800c5c07382ce50499455fa1dcc095c8dee46f7a1be10df286e0037101b901b9c07380386839781cfc2fd108490bd5d159e053c03e5a11f85f943ab8433aafc4832aa1a2c0d2206a406d781b7825b22ff0432e211780cd40f6f4a82219180ce086286f2105e34325819240bec9bf96db73aa002d801309c5a42afd0b883a970787a2e380fc08a7f0af705991c54c2afd14fc3a9203f02223dc54cbe3d2b7ea78b1b39981683f8b7318200a178d0ae60aee0577815e40eaa077203ba01f580fd007ea03f68130873e885c4055fae8fd09120a7e055fae90c0fc6ba4242e28d72462b2b11903d72d8e00fca85181af281ee174a210921b72213c074b686e0073f8db6d0c92302e455f02edc18bc072a4338a1b903a1c2afd0cac8dee03940c51d2c88302e02a9019950c4acb160932873c439ea39f90dc006e206e701be80dfa06f90b220a458095c84826e513a411d2007e19ae4b5bb8447b74b820022afd0f10af27563c817180c1807e15349029fc52d2886e1cfc2e89c177e8d7e4360a19d40cf40674034581a0865dc9da208c7049842ec898d90a703a0c467fa1a010d028682433a833b80cf0067a034581a440d6c0daf096ca1a140d72068903570cbb969640977025d0bfa97e1c10010caa84644231a58e42ed61b57434621a3519dc0678035281af419de0bb6420722ab80cd8042a0215852e976087e3832b21c212b02a47273c8b9ef03c42d6c0111e1f865e4eb77715a22b6680c1807e1429b014e00bc085cd02eca63695b3b26682f1a19590c70063971830401424ca10500898044e025601d780ec20eae56ce0ad9dce943abd358c1d621d1c8b9f1ce58b3481d5e875842d8b85f9cd62d3647062339c0b470178d0eb08b0f14b4a16000bec86001cdd211500bc28d7e433a9466855fa178d0e968518027aa303c09c8074c5643817810bb2267802d6a4aa4ae2c3abd42581d4a0eb10abf428c148e824ca19590a8a0546054702a3c0ea2077003eb01f701f7e04a6065f02afd14fe35b007d7a30bc730696644447811101b7e8f0e43700ad110e20053a029c017340f8087ca4322099915fe4864c55e5397742e5397e855fa1910245ed6665688853a029c01f010f9486440326aaf2878722e7dcb8c18b809c806e003860a1f855fae47d0b3c395303eca2c3c72c08571056f8e3cd723004f642c081600593287024370392a97b88e3dc625685e342c0816000bec858a032581669728686e01c9507d982f1ae4fc5ee2391142c0816000bec858a032581f65728686e01c950a541593285b6428f06f3039c024bd0b70194a157e863002b882b7c39be391803eca2c3c5932b12b42c081600725486e00376837f80e100736022d026d90c4c140e080285e346df81cb4082c85f64242027380c962b6a42d5157d855fa1f610afc38f95c88a15c438a085e3438e21c790dc006e50396839d97e6cbdc4720c312b438f238f9592206e506e7039d80e0c2fd109eb040142f1a162c0b1405f6426c01908082caf5606dfa24b90dc00b7e255938f30e28238f959220dce038304f4855fa15c415be04f6438324d69a41c1e21c6441005157e85e342650132c0e940ece03cd01e900f4c07a91c6b0d6c00f3cb8d203c1a29f8185e0b9f027a21c0962981c166b60079e444781e0d5e4eab444306014d80a74053802e6a59f83bb01fc40fe6e3121e3e076303c701e35c5a41fc1c5a43fdc4c16e0a6157e85401c5a8d6c00fe68b9f061781949521a0e7746e701bd8c0f4d6c0e75413a00a2c0abf453f8e2b5185e34867153373143f02dd050c18be86163ce176098c074903b201d980f30079b03d101e941e9e388f42e202afd712e0a7f1c3da2e384f0a1e0a7122078245c704af00f3a95ee2cc90abf453f278b82740e225157e8a7f13c58b6603c142afd14fe387c03c12e20d15be9d660b98367316c0a1730302c36714adfa9c68244ad989c2e879d9c350e1d91a1eb86060450762443f885250d1086894677019e00cfa06815bbd0655465701564aeec343d0d128675033c01b0c1b5e06d1249119480b221804832686528840911882e68ce70946c2afd09d00a7f06178e0a470668abf5c1922b7c0ae0056c0517817285546339c1c18815f8251a85994200a178d2d1c058a02c58649d0bec8416439c21ce50c8404d8037001b8809e8870006fb01cc4139e8bff532da16900b4652220b94d5d20b94ce760cac87024382a53f16a7c86e0037281921a60412650cac85d002e90174c0ba805d503ad03bd80f4407da07e701ff80cbc0cbf02e50def40f1a84c102d803fbd702437cd0fe90abf428b09a485e4eb806428c028bc0f628f774310811506a9ed532080285e345878dfcc0f628621022a0d53c6a980f775a2d853780b32951a02c08160009ea85f6427198e299fc816650b0205801beb8dfad6f3e064b29b7040142f1a18c02a34145f42fb213d50e5c8432037101c8c1cde9a36157e859942c4016246a24908a02b88d20c27b410052b4e94c44381218b80dc00dbf039101059117e16b6157e863002bf06b190b62071d437101c841c9c0e6e02d325460189c85186ef1049a0229ad1e87f7a2c3c6f6c86e017b1a16046f341666157e85e3437981c080e38059942c0016046f4e05f65bcf8d67d09ea8478056f892f8200a1cb91cbe86e206e701ca40dcc16c60b81040142f1a27380c12143f082d071c438ea1b800dc42f634727023bc2dd413080b6018e7177f0498422d812e00a2489b7687b045e290f0cff4341a19d419ee06c306d781b4d6d5c1b8037d41b800dc40dee06fb0a45825742afd09a80a9f0292a559827b4dd71ac4cb1e59754c5d10b0205806a6b07fa42d88fee82f1add3032b41005157ead700271012140ab604f2450fa13540e1c84164372022fc0dd810da0b848dce0e570478026a0a52d7efccfe40b30858802c48422828be84f6431201c0d6b2486e2045781ba00e4205a945b78425830c2d7398ac8788824c219550d160daf036f04b640946b43e0cb907d466e319fc55ff04d5045781610879c1005082caf4b02c70138d7a5436fd0dc686e0037201bcc0df01644303d36d144370db6516be35b31ad8217100b8a2ca66e4f05dc6b7b04c2024ca2afd6dfc95bf4278813c013be072d4397239791cbe86e0037101b901b9c07080717839fc0e1a0742037c0383c0e7c06e60849055840ec41ac51add81e110f16878a5b1c0b7cc6db6b5e5025721e150abc0460349d334602f1a1d882d1c1ac51add81e110f16878a5b1c0d7940f0ab6e4439e21cf50dc006e2039801cd06dca05f64cfa816340c5c04e40c1704d632f7065648490db700ccab6db432001d01281e195218bcb9a6157eb17b0cad07750261016c04f1607895793a18300b9281a6098405b01b3001dd46cea860c1b4d0be280f12a692055fa19550b922f910b47050f02d2c07b95aa18da850ae0056802b6014606870b3ca56350bf451ebc85491abd819710e70873943e1a19a80dc006e2032201cf00e8036a403192367d44b06a820c380621148f87ee97cd8aa885fb40f5e43e1aad110a92cf326d2a078942e304b282520d0de091236925ad91d1a855fa703c68d0943c0bf3060585f0487cd4517814600f728f5e42aa858150d5686ac4357219d419dc067a0361836bc0dbc0690036e01b4868783439096c9c3e97938d9b83c4c59114ece746a302c15bf0a1e2f828200a1265382215ee17c5256fd0e5a8e5e437001b900de606f80b2205d853b14d6cc6b6085c402e28d9650ec4a784691f0abf5ae48d6ec6232278503c221e290f16851817cda56fd0c26072d4397239790dc006e2037201c201c5e0e7f03a101be01c1e073e08490d8e06bca361a43c2a15a40ada320c5b930d7e46bfa1b010d8286c2433a833b80cf0067a067b819d00d160d3f035201aa40d6206c30366836bc0cfa0685034801a4c0d440d2f035301ad40d0406d206af30c6824ca2afd6bca07855afb8d7f11b3e86d3433a833dc0cfc06bc03418cbad553a889e1b02225bc095c855202b922af96e4c2afd0cac88be4213044752114066a0bf1accc855fa19550cac86335ae435ed855fa19550cac86744677a19d40cf00d9f036c818cd0c503024032e219982ba28665464f02edcc804d7686ba686744677a33d90cea0678067b8367c0db20d8e599b0cff4341a19d419ee06c306d781b4d666c10010930b2eb554ea117408bc040e444f8b7a0251cc465163e76a61b5e86d8436ca19d419dc0678067f835f80d7a0cef1374aa9d855fa1578c8a468b45b68338513ab8c0956b020cff4c56adab85c735b082e20703d65d4b2ef2d8b0b1e02d8358897b904168200a2afd0bc685f64304813d509e88518021209b6869f81a900a3214b2157e8dfe0381013d509e88518136d071c471f21b801b9c0dbf039681c19551410050e0487064370037381b7e0e3e020b216242cc4cfe4d63430bc0984348e42cf0d37d0b88212d6ae906c34362a19d40cf00cff0346b025832aad50ca294119119fe8680433a833b9a8bcaa8c67380abf42f1a19590c6005dd19caa5a385fa2aab942b8015b00a300738439ca1ce90dc006e2037201cf01cdc07400392816c9161e26895895a16000b0219f502fb2313c5ad0862d0332a19015654d4542a50b545473706555aa1819712222062b05dfa51b43194367d44b0661609308db649ef233dc08bc4f560bc687024382a1b800dca072d073b017d90c84a442080295a74a6221c0909c8062e0370055f51b7e0e3f0391010590b3a08bf02d6a16f95b5432b80c7a35150ac8a9de832aa115022220bbf5a78819716a0ad3a60cea0cee02bd01ad80d7242926a0e178a0d6c06b969ef040142f1ad42c09ec84f5426b042a484541c092a3486e068fb337a358b05fa02fc34f6832aa32b80c56063246cfa1b410cea0cee035b04b650d2006b902ce0aaa17b341671a6dc11500a9a09ff564da4fd834ec36bd0db086750677033fc1b3e06bd0f398462832aa19b80bb4063246cfa1b4d0cea0cf7033f01a0d68f4b34969602b671a6cb4ca82f122fbda65c1789187e147402f0a8e6c1afc8d7f433a833b80d6c06c3035c816700bda85f9167f065542f0a35f90d828675033d036bc0da4065c4e08b4bc839e039d80cca864052213451055fa84b4287833954517814600f0a87844315aab4861f81670ac24100109308466046701010690c349142e501785157e85e246bfa1b0119dc0678034981a700d12049142b1014e00a74076c43b52a6210a300ecf43108115013fe85fa09a5076242e7348997c507629a42a3bb9690c05cd19ce34878e8d0d1ac55fc6b183bc41729096cd1485e4ed1e60e048705437001b940e5a0e76324f0dbf03968b98120444b0268ba31ea42e20d19d111e3450055fad1b90a300f5f4e9b87b09a2601ec1294ed13a553c981602b82fbc8e8d1cc0855fa1e290f168784428c0d1792cc88dbf43702fe099fcb4258d62a21b9a2a41c711c7c86e006e7036fc0e5a07062d2d1c1117c533ce9a1d2223d7c541c713216b2a22c88beba0c0626fe161ebd1a0800acd408e50d7f436021b0919dc0678067b819f40d440d4f03530357968d41564e2ac29b8297411c408a4bd9a0b68d0be0c7ab26e5f842afe0930865553490b668259a05e0557da6b7d0674aba80b90342446cfa19d40ce8339c1a12a4b343540cfd267421e2a6788856019e729a4867d833f442a4817890bc6aaa319ce093dd0c882f910b470ce552d2c2fd159d2a1ce5680c06e2031921cc40c380bef0a94218000bec85804b8b05e2432aa18040c56065c46d7a1b6127bc86750677014200a14315e291b071c471f21b801b9c0dbf5d650abf55518ce70672aaab9428c01ec10b623d7e157e8655465701998199e054d02a588e6c0c649528431402fb867b20bbf42ec8ad4d49ee9cef02b41d3386bf235fd0d8286750677019e80d1606cd033e81a085b0018b20f14b39c674333b843102c66855fa15c00ad0051815b3ab1a99dc42afd673a857002b4028bc0a3033a353490ae5958d433b819d033a5824c2ceb00946868b4346a19d40cf00cff067784b34419cab9f08c90655422f02abc27bc2bce032e2176960843dd9358c1eea0f14b3a00d63078b838f21b941cecbf4a5546ce560e38871e437001b940e780e7608492fd28200a178d5f22168e19c7213d50b02aad6080285e357c885a3809ec84f554b4a1628086a50520d16868d468f219d40cf00cf706cf81b141b6cb6ae08b61d380b5b040048132188408a82f4946cfa10680cea06c326f10498432aa15040a84054302a201d400edc0f2f03cc81f4c1f6e07dd03ef016c0257833584306030bc1f5cb2ea42e202e380f0c96082bb9334507d72cd410b880b8e0a1e01e192ac2be2a65d4860d060f05b150d868d8e433a833dc19fe0cf665f505cc2b5d0abf458f0cc8515be057002b4028bc0a3007b643d5a1308660a056654cb01f25080285ca0a1e019342ff216640a7e0194d4cc02caa039c21ce50f0c86e00371014e80e2a073107bfaa7d458ca13d20b94143c0b320c0300f92a996154f01e19098205664355a1ab10cea0cee034e0be442d1c2f9b027b213d52d2c07ab4267026dc0f6c89fe461f29ac83170a1f8355a1ab10d5c86750677019e80d86069c03690c04938a6428e098427570f4b8a6800f0c85cc0ee9850f060181d1a0c0b2f8282611433824c21d4c0ee4128e4eae11920930b256429b0158c0ac832e142510c5f8603617820800849859522119408cc08ce0250012840e8a0765076f01dc81dec077d077f81010093a32c803b12cb300880cac60da286780344811002484cb0110dc19c965630458148b214150df886e50e172f8a45cf056fd2bdc072d472f21b800dc806f3037c059102dee275803b5229b83b6417890caa86344319a672063f432a742f20a41428ecc80e0bc4a8fe58f49be282f12c9a46526905d554b235f90d8086c1433a819e00cf40674035a81b480c66860513ab8593824c2ca256518893e13aba19d14d3819da3a80ca2a62d61e0e5956c7aa65003286166931ea824c217890caa893e032c8c9e9939c12610caa9d40449f0196464e88d9f4369219d40cf406bc0360909782f1218cd633a05e046bf21b010cea0678036181ad437c417b60bc485e41930a9068200a178d15dc077403ea31f48ce4817890c688bf713aba19d10cec8675067701ad00d64ac0209308655591fa17440eb2077a05df235f90d8086c1433a819e00cf40674036181ad40da4051602f1218cd4eae059354829060824c21955641a854102a10150c1d3c075003b703b7c0f3207d403ed03edc0fbc093e032c8c8910a2a04c202b321aad1abc8675067b81b082e281782157e87ab428b0c8640f0c854002e602afd0a3017110b2232048260815990d5686ad433a819e00ce80689035a89a4c0926b1790925051663ed0c5e05db96bf838121c150dc006e506f701bd5811c58216c3417890caab1fa032e263191b5e8bf7033a81ad02ca4c72c0c3a05e14d6d31c282da31de894d18fc8200a178d15de057802bc81d540fd007ea03f68c5143c44bc9d6ba417890caa86b4435aa19d40cf006c306d781b440bdaa96b0cb90400424c2195563368cae18dc21010093a31cb18e6818d11b3e86d2433a819e80d7806c131d5061d061fb1c4835a21ad50cea0678036001b44636e2efa098405e146bf235fd0d8286750677019e80d8606b003690c5e0319c13098db41af13464b34863642f270ea02d748200212610806049e18ce817811afc8d7f436021b050cea0cee033c019e80d8606b0035a81b480c688633430eb17882f0a5c546bf4c65d0da4867a036098e9831a218cd098419c818c6a1b0d0d8a8675033c01b64c82c17890caa99c0032e244d40cdc062916c2a62d50bc08bf7033c0a4490d6606b5560106c1433d01a09808419950aa6b726556210020bc485ed42be818142c84569d2b2816660e448723437001b880de60def0b22092e8200a2afd0bc684ca0265813341e5c87934242828bc0ab605314a5e04f2869f01af40d9c1c000285862c8200a178d0ae60aee0577815e00af2075303b901e6c0fd407ed028b3145837001b941bdc06f50b223023824ca645587d42afd0a8005cc188ba25f82c888dee46f7a1be50b6006e00371037380e380724039301c8c0e520e7e18908c46c0fc6acc503f2ac4a80fc28c2f0b33063002ee82c78345a05b30319a18a0177e85d90b57060c02cc81f853b5296c5486d2757832b2c3ac3f2c6b1527049d5e0b6031004306013080fca865654b481f852d8a86c3433a835f860728dee46f7a1be50dc006e206e701ce00e520e7e1817156a983c01f8d098430b818740c3d83f2c12651bdc072817af84ae832b2c0e51bdc8def437ca1b800dc40dce039301ca41cfc302e0332a19017ee435f91afe86c04360a1b09253406750677019e00cf40cf716ba219d00d160d3f035201aa40d6206c30366836bc0cfa0685034801a4c0d440d2f035301ad41aee0682036903578171e86344319aa5e4080085e2554eab3804eae2d0d0c7e2179017ee059242160b0e824cac29d0d82929a033d0b5d10fca86d202e2818d10fc2861c02d88c2095eca84b50617935f832b2c25d0ccc05e145dfa17140bb207e143f2a16c4165e871c437001ca00e78150a16ff06555843019711b5e867506cf818cd0c5005e145dfa17140bb207e143f2a16c40b56929b165f06555840219d41b3e62d2165e92d10b4d307d03f0ac1f03f2c17142f0c16c45eca895e096c8bbf82cf0b3145ff807e5432aac0e51bdc8def437001b880de60726039601ca4125c892f54bd811f008f0047603e621f0914dc3043182aa2ab8177e866e0319a367d0da48675033d04b650d5c5bca0bc48655432e262b01b5e86d8433a833b81b3e06a5035e818d10c66861e02f6a18180c0818fd0a5d065542ee832b80ccc0c3f02a5817600c689591463b85b9832b2c08d0de686f4437001b880e50073c07270c0b00cca8bb703248b7f824ca19000b728baf05dfa12b90bb2bd7e36ae119231661956209212661a1e8689433a819e00d860daf0368adab824c2127860208cff4341a19d419ee06bc0369a68c831a2a640319c10010930844902250462824c219550a88076e550904014497a4d7d0de686f5457f81b800dca0dbf038f010590b12166a22ee868b4346a34790cea0678067b8367c0d8a0db65fc50401484685e3824c215990a94054b0251a4b6425ec19550aac2fe442b32176976f410cc2e14155808fc12f616bc2fdb28d3071c3a9504780497a566c527c17582dccb34431a414e80a7007c343e6a19102514a65f3d9d05832a312fbd0ca90abf42f1a15c00adc0653432a2192ca4c41ab91abc867a067b81a080d84a46219fe849a08e6247e0a300a2f57130621022a05a19548849883202c9a82f1a19595954a9664379a1bd92b44858a0370037380bec873c073b831fca54caa685e8c981e42c5816280de686f54b3081b800dca070003828273c27ac2afd163c0a7f02610be405f2ebe265f2205c90b47050f17304144c0a28051507b7a1eb52b4e85c92bed05165f0905c405c703c3d5f149df82ac30b9e4f072f8402e4858b01e1e8b8e56e5086e02e4aca68200a178d4ef62cb44497a24b91bdc8def4a9b212100dc006e202f7010590e040701021211168200a1cb51cbe86e006e701bcc0dcc092f4497223bcb63461ac24c4153025942c3c5ebc2cbe08028dbf039404adc20b412082e0412650e38871e437001b941bdc06f5275527bd0cad04014379a1bd50dc006e506df81c78a5dc10050bc6858e02c6908682422ca4845f8436831a2654d28a2367e5e6e16440c0b060790de686f4437aa1b800dc406e506df837fc0e0a071e17302f2d86f721be1294e06e00372037f80e04071c03718397809ec84f542cca9db00b000581136d048915b3a1710171c04e802f1a19595b3a2ddd13490bc4c5e1685f202f9818600cc6066403af01df85ae61fc6157e8fee43fd21fcd14fe0c2f0ea52534933b42afd5dfa2ee843ae01df00f4807e803d8a1fd11fde92bc130581fc10a30bbc6157e875103b801e680fac07d843d621f651f5e8518053f830bc3a94871c471f21b801b9c0dbf039681c182cc8b9820802aedd4209810501d5e874b475721d615b380b0f5bb9054b0cb90abf453f8bb491e7c879e43d0216c40afc0c2f0587899dc59742afd5d8c0f5f43f183bbc0fdc85180af705990185e168e0afb2e6097608baf10eec8c2f155907798200a178d15de07e156ba87e5855fa57b85c902eb007ef21ec12cc8168e0afb0146173041cb40e0cb98209308abf4b47099dc2bec1d4a07af214605cc0ae98572e035f90d828675033d01a2c0d220694035201b0c1b5e06d20251a80f173d41261157e8518172e0b7a00946ae604b32080f05cc28675034881a500d4806c306d78b9e90da086d34677033dc0cfa0683167a2119112ee04b8044f011593e5a80260caa86344319a18a052f207b94b5501f350a702e6e466785d502b34195525b2065c4335818a4a9fc2afd0cac865d032482edc157c06534a08190e867fa9188200a178d09eaa68b09ed086e0966a2478091a1ac60e9985a5809ec8674433ca1f0d0f7284ce033a819e85b7a2c72435081a800a3455d6157e8c2f0adfa184c1ebc8fde4396a1cb91cbc8518037001b880dc806fa0384038bc1cfe072903a101be01c1e073e08490b83c5c5a92cd448f2186824c21265157e865656f40128d12de04ae42a902eb808b02df356e4a42290cba064905db816382b7c8b7f45b7025b90ad206714314031780c6687b94369a11789eb4126109328d7e46bfa1b050cea0cee033d019d00d1606bc033e81a080da412cd0251ab3d108c8863344b787000097004564257280255be6853a026a07c3855fa154808b02dc942802b3310c920bb7027ca15a418bc19c60d16868c433a833b80cf80cff06cf81af459e8a6e90c67045608c92cc55b6d0abf54b529a1915bc0acf02b581c710e3a871e437001b880dca072d039e01d040e800e7616e4a2edd6e14b71032b419f019feb3d20970200908ad06654320292782f1a19240ce28c9f43169498833a233bd0cea0678035581a340db2b28e5b5292cd433a233bd19ec8675033c033dc1b3e06d906c7018d159a218ce0caa998505dfa18d10c66866e061f819710db093de467701af4e0044e096cdc30bc75744b34d62c35f92d94ad760bc28d7e46bfa1b010d8286750677019e00cf4068b035201ac41b5e069c035101ad40d9206d2568717115b0306554657019b831f817820b98b2d2093084a3422f2cf4838421c250dc006e2039681c0c2b7e13da08f06fca185ea5aa0b68b57a0bc68656430cad69838121c150dc006e506df837b80deaa4560c34a5a2080285e346df81cb40e66041642fb241a00b1809ce0c1705e14a3a035f91afe86c04360a1b090c688633433a833b80cf0067a067b819d00cfc068b034a034fc0d4806a9036181b341b5e067d034281a400d2606a206a7834bc0d4c068206af0a5e459c00400424c217890caaad0d0c7d219710bc805fc05fb019b80cd60cde0e118b46909342d1e42588227c0acc840e5671029dd59c80519052f210ac0850118e0800846242322213845f412610946acf44e1601170137e2d1002b3214b855242a7a0ac42ce5567085218200212610bc48655465701874199c0ccf0316218180c081c2816798128d59e8845c04bb012e0081c85665672a29b80a340521420c9c24966c0400820021261093404b2444f8103909a22ce41673815990a4413a80ab50561167101464ac4c1001109e857e3b928a6e0a350400424c2b368081c847244af93c982002100966b41189552e118e0800840e420c0106c2324b3142f0c178932aa19560de6aa9c4f012ca90c690abf432b214010a0a8572427ca1894a4ac17890caa8d7e4360a19d40cf406c306d781b480c6899550c670d9f036c82efd0c688633461f92bb8c1689e00125c892f4200a1265090404840a1e18078a3a19c88a1e1cac94bc8633838f24d71652c1831091c7138497c12094a9412610caa84a342ab015990a96065c55a3148d82a69c4c832114d18200a178d0b36859a42c0816000b100589210d0401438e21c790dc006e506df81bd4125c892f421990c482f1219551afc86c1433a819e80d860daf0df0a1b480cb886030315884fc2f6c2e38efb412650cac8545054701eb137ba1f020caa86744677a19d40cf00d9f036cab7383cd24f4832aa32b8195e066658b52c6258c909ae52fd0498562daaa0835621ab919dc067a036e01b4828f4a77e56a045be080085e2560ca15d00aec0fce0203010200bcc05e807b7a1eb50fc0854d03100aa8c4cee168e0afb059905572ac2b433a8b0b5091a091e161a8401512bc045202592996c0d2087cb4677015540d58159a155e0566435621f9119dc05b1035c82cfc3f14b0a0584040160d900d9f0308863484af011484cb6046443e5a1a090a7005552129045e055785d50419c85664340214e8aaf412614d242bb10251aaf3108bc0aaf15ec81ec5606484ed419c848c0b808cff832aaaf641ebcaaa3133b859905572abe84966a21bc0916091e15e7219d10cec8cef433ca333c0a9606750677019e00cf40d9f034a834f80d4a0dae034d01a80473609ee028c832380a16981f09c120ce467fa1a010f6086750677016c4161e06b6035c83d7d0b32859c061f815e859fc15340c402bce0d5008339358aa39b0340254a119dc06dc28f512cd448f16f083d521ee51eee2aa3133b85a382cc82bc105dfa35f944b04a8a0bc6865642ec8989c1eec8654458781ce10b3286e002c001cf033ea05f64332a18b4c8741a2d0d18868d433a833b80cf00cff06cf81b3819de12cd106721191573e07aa431009101473618b20800845d02072114408a007b103d823d7d55643d7a0bc4ab8942f501794179e28f955c5a19d40d90061142201e0b833a04b34f05cadc0570c07ad56cf2b7e0d62a45bc259aab66433a218800cea423a1edeab7b431018ec82f0a19551afc86c1433a819e81b5e06d21598865c83f021101574c178956ce85e602f408b7108807a7a08028dbf037516cc8f3a2b5e824c2195556ba05e055a30197127bc8977559305e146bf21b010d828675033c019e80ce80689034104b35568493dd0c8819f54c59068b433a81a6c0d560d9f02b3218c947360a0f0e299528824c21769564c9ad5559c10010bc4840d04c7013200992074907a78203c179c05e915880acd5599c1560286418450880aab6561e2b05565f051403158633832aa1e755622ab1b032e2199856080790495e0172828781664158ea9d1018ee0794429d0152c51f44af00b9457460c560792495e0172828781664028b09a482d6c15650f2d05160c67060c56070abf432aa144c145e05180319a18d10f248790431014528220269d828a9c4385870abdd0880164e4ec81642080085e242ba015d42c84ab210ac60a76157405e18617879d839c2997d0dc00dbf2cc924a9432921ce10dc00dbf038a81cb44ed814ca554659923d3c1f820bc48d7e436021b050cea0678033d019d00d160689035a81b240d0406d20319a18c917de2ad442f40aab0308c178955a085e9155686118200212613da220ce423227b2c251c2ebc334c9a40251cab0c09308516135409a41548c10010bc485ec0203010200a2c26a802f0a35f93cde5aae0802859a42cda162cb44c16008594188431941459543c2c3d4b5416510b26883e0217040e828b1e978200217890ae805750b23049844af85a28200220bc083416860b9a58ee09eaa76c09ed04a3455785668e8d277e93aba0ce837001cb4adfc10052c962a902177082f08ad05e243f304175221017b60a3414823ce8128e090a06f5437281c1409ea84f642728139854bc105a3dd69ad220d090842cc905e354e30a8481f5c8b5f152a226dc09ca04e6027101ed90a282a64153281e19098229dd438121c150dc006e50396839d80bec8bee14d6219d40d561588429d0a95c7bfc5911530410050bc6873c4a0d073e884902e7952c410050bc684d80212017d920e6125221aca69e2124064303268650855fa178d0cac84f5438121c0d0e088705437001b880dc806e506df838780e2a072d039e01c440e3206f51512013080a2c2a3548490a7f50c94064c0332a17d95284a8061efeaa3103c322e793ac42e380880053a0ac421aad0d5a86ae433a819e00cf40674034481a0935542afd12fc05690b2201e190a2c0b8e02200a8501efe851b029d014c52b10847c095206ad832681911267ca71c0f0c84c102d80a7750e048705437001b940e780e7608490173421da06544a7e21901492c1544135e0526452f8572855fa1959499e86410332a15740ae485230a65040142f1a26dc09ca04e60271010590bec87b645f7013600b0429ac433a81aac1b3e1588429d03dfd0c860bff430e018d1473654a209ec9563027aaa698099c07b644db8139409cc0f7f428a042280a74158843d5a1aad0d58867506770a6b10d380c3e13fd16445379040142f1a37b90df086e0037201c080dc60e5e133184f682f1aa6a11b7e86e3437321b800dc80dce038101ce00e7c0e5f027aa13980bec8b9f21db05e243618428c20e217b6173e17f94eb105e3427b213d5251489af02731085820022afd145e051803db21ead08c8a0ce422801174207414e014dc078647bfa223c173e74d6157e85e24517814600f6c87ab4315030f82f6ca4502cc8128a532f81c0929f886e00325019305284a4420a6a890f082d10b70e250485032685c282f124b8032ac393d1b9c1c52171e8d77433c01a040d80a4620e2a8716437001b880e70a4ce0c5218ce4cee9a1a4cee16660be0193e0feb05e34c0b040a428781cac4379a1bd50dec95a2437001b941b9c073c038f039dc212405994329a17f8a69c11e852741005202e126608028dbf0394010590908170a157e856d0b222149535a037ba157e856902b6868f4dedc178d0cac872d039e017d90c8a19961bdc86f8437ca1b800dc80dce039c039781cfca4c60e5c073d08149ced855fa15a42c888def437c21b880dc80716070f97dc8312a91f8322074d82f1a19590e5a073c02fb21938332c19592124148f0ccb07084384a1b800dc4630a0930974c419d0458324116444eb106e64b171cef82f12a415483c1cb40e781029214b0abf42b88591128d619460c9a04850a671a000bdb05e142f121b010d828678033d01ad40da46fd20bc499b602f6a18cd21781b0e0bc4865542f5017ac0c6a06360637031bc0cb4065b03b003bf80f0007a807df01fb00ffc0fff02f282f3c195e065813c82a1fd511028d342e20a36951b205cc140b0f1e946c229d946a4a3540b9828c91e3d284902e60f1e94588a3350a6c0abf42a00a328ad34a2b831440f1e534801001093084a34345a1a354fbc0675033c060b11a1e069606a701aac1b3e0cef0813013b509d885664b0382a79081c851d0216891f824c225bc0934a2ae14ec0a6f14450f1e944703c7914ec0400424c2a164177e8977025d012f02ea820ce42b321a010d0286834677019e019ee06930344834bc0da6091f4276a18d1083c04fc028e84d3855fa150030e08a6f13c9a61f83e8c21b8510285c4043f83c792b4c18f1510112ca25a904410fe5280c142aa14d814ec0539053783c791f1e87d15439a21b80b989f6650b405cc024c25fe450ca8d7e4360a5f6c0cea067a0c7e21a2c0d0412b8094705e05430840c52e261a320932895e0ca4011e02c8804ae4240849582f0a1b052544067a142918fc942603c79509ea1460d045dae2b4c05cc3145086e05cf09f1cc9541261504c849a4d6d0400424c29a5850528675033a01b3450628678035401ab40d8006d102b3217810c6684ba0316212490d14867a034c013b52f2813b20800868906978124d092484ed427621078b69c12611a1e0d7e2527087f140b040c50d16a7de033a8343c0d2c0d4e03558367c305884934276a1599204c5b5208009e99433c033bc0d120d2f0249a124909d8846c2da70400455fa17104fc685360ad3214f80a78054007c7a1f454fe426900818a1a2d0d18868d433a833b80cf006960352833bc2cf8154f4268040e82ab011f82ccc86a44352a19d419dc0d0f034b01aac0cec056649718553d0a3a247e4f7227d913eaa58b010fe3c7a0d168675034b013b531a813b214ec0539078f274d47c7c9f3d4fa08b8e03f9284b13ce49f2078f42afd0caca7cb13e30f1e85c701fc942589ec6305c99482c89182e42b8859111bdc86f94370037380e700e7e032a2194d0c92142a2a6d086e13cb03c79171c0a7603f9284b04f3807f9458789a180fec9985081305f6c0c66a7a513d325e40c7ec9a3cb96415802e588675034b01ae044dc04ed427625cf4818c1261093407f9458789a182f5e1fda329016440c51214e414de16fc1f1f0abf53ab03c7914fc27824ab0a1b991b9c0e5f0adf81730a1e49e0d4ed060b63a3464aa4ebc27694ed506f34841277b8c0b050f0395885e34379a1bd50dec95a2437001b941b9c073c0382839dc212404f6427aa6b44329c10052168178e0b9864aa0b98746a2c8886f8437203978adfc100108522c3a095c892e4497a1200862456fd1cbc86e4037c059100b9860ba31721006339a100209122705429b015840a70053a03e8a3e3d4e461e0b443709d080930a6900251a1a350cf00cef259b05ca0e779d33824c22afd0c9a04400966a21bc0fe48674433b230bc0b9406750677073bc29f80cff06bf0367c0d2a0d3e0e99a558c0bc086344270014600f7a89770285a1ecd13ee118a157e85c405c7024780fe48c2f0afb05a382bdc06440326859900ca4a65b4e99a1ce10e728550023d014600dc006e203d9a1c44354005284319a13b8135e06282afb0498455fa9a4814fe26b642e202e380fe48c2f0afb084b02d1c15ee0b3205a580f7aa6cf13740128d0d16868c433a833b819fe0d7e114fa1af4419c9c00177f0abf42f1a2abc08bc20ce467fa1a0d0cea0cf7035201b4c2ccc063443e8a1fe5161e1ac602cca1fd90b00062102fb21ecd09cc051809eb12cd44378122c0ce886764677a19d419dc0678067f81aac0d2a0d3e035281a340d3410314c0f82abc08bc04e002b3211890a1689f613dd26b4496512cd824c29aa00946868b4346a19d40cf00cff0687833bc08c8a144419d0498535001781318886c1425c019e80d04833a093084ba04bba13e85870593833a833b81afc0d9f035e89a302f041261097804b93189109608010498424d0257930ec44642b34138c50f4317c2d6c8630319c135809aa42ca2878168e1096268582d89d3a8200a1265358c05994b5f016000b0204ae4cfa810590bb80486103621901313c99b832b4178d0cac8638031c86528200a1265119e046a32e3071c438f21b800dca073c073b042480ca686544324949c83220526827aa139809ca50522a122afe0e709c471ced064202c00b77855fa178d0c9a16871328019490ca6864202b8017d909cc13d608028499455fa178d0e708739437001b881bdc0e1e038a81c44095c890e0b4d214cd09ca04e6028da10590bec86440e94223d809b4056c0a51040142f1a2bbc0af207ea03e62193416fe87284f548729832921ce10dc0073c0849190e82f1a190833ea05f642c5058f90b328dce02db01cac5bfc19554642853602b08158814ec0538029d093b90cb0066a126b897ed4c160c2f07d781fcc0b92982a185e1fc2157e8c2f03cf01f840fe207cd43e1a19342b7e872d432201b802b7c8673039c06518200a12650caca5ed42a281518151c075103b801e680fac0faf43e0292d43e541265157e85e3432b297610c700639063b019840ec2078103f9a1f490b940652439c21b801bdc0715025721570a32412650caca51042e201238123c259512e2217480ba807f043e323e7d0fe8857e0322019340b7295720ca509af17ff259002f1a96f50be6075e03bf01e94e73c1265157e85e3432b2967c4afc07ee475701dd80f9a87c34322019342d1c0652439c21ce50dc006e206f701c540e7807400257242480cca969a42a8813984a9817da08028abf42f1a1328099604cd03caa3cb90c88064d49b704530232212c90d008cee0d210401424ca178d15de057903aa81dd00f8487cc4322019340ca487384370037b80e5004ae448705c28200a12652878254a52baa233c08d4076b50f10eef92a5a19344a9a8401424ca2afd0bc686564b47015f82cc8844b022701d240e9a8644032921ce10e7286e0037101ccc0e78072103a0042480cca855102eb095300cd28b4e42fb218700c4a059602730182d0e968628487f0eaf2cc90623291f074e2cc924fa42f1a19344a6e85ee02c5054d84258059942bf01f111d5e0eef0a42a191009cc090e03292504126ac100509328abf42f1a19590c6005dd0b4706e5c425805f64321016000ca4859942cda1ce10e72873a458781b800dc406e4039e01bc00e6207400392842480cca85b242eb0188c0cd285bc45ffa1544119e042411ef040042f12932110dc24c444c7813200f4407a505e7017a40f2c879d42e50193429f815631151879282f1a17c80be6075e484d0f9e43e6093d43e741f110f8aa12c358d040142f1a132809960f2e4ab384f48200a2afd0bc6a4d842650132c099a079a03d201e980f5207954797219100b92064d126b81e79185e24a95267815b0279c930d171c044049910499455fa37b80e2a04ae42ae0535838121c150dc006e5039e039d8212419420bc2840051cc2203cf37c8e602f0c1005093286565253a15140a8c0a8e03a881dc00fac0faf43e021f29185e05ca0326819100ca4a4a9439c226b80dc00dbf038a8105909ca14ca0a4c95580ca5040042f12195547228bcf02f4818000bc8247f46bf235fd0d82a398433a833b80cf405c4048f019d01b5e0690034101b480cb89f69506728e6d0ccc089e044f8114808b6061c02072117448f2860c0319a18a0185e707a0bc28bbf42e2024780bb21715487d05e3432b291c10be8063903b081e043aec140e29f505e3432b2503847982460430c8186c0ebc077e03f8a3e390fa087bc49fa219340c88750e48a887c647cfa1ec51eee8644026a0193409c406524279a408473b491390e9a874b43a721d312bec556a157ea44503bb01ee5287807cd42ad813883db4879e080284995205a233c08d2907a0c401aa00c650cff06cf81191419c889e044f8114808a6045b11cda1870323a866611f4818cd0c1823fb120001959281c23cc10ef890950cc6077e39cf0401424ca9071483288cf0234812a8129e1be70ed107f007af257d8f96c12650caca40b42e9017500baa07f443d8a3ddd29de857e0b32216a1259c36fe48109cef0b3221e7855fa85190f6a855b02710193428781eb243cf0400422e82ed9081c972d0d7b0abf42f1a19590be80638031c819800ec2078103da21f213ac60652428c02a7c09a814fa42831ea58200217890c500601031507079176c86bd4677019d8081c84260617810050932940e11e60877c478288cf0234011a408d404aa03bf01e04103e094f0dfc076b83f401fa80fda07ae43e121f310f7084d403268138829f813ce0bc6865651d2a75d82cc88dbf4371a1b990dc006e406e701c980e70073e072f88eb90c3607b249ff87bc824ca178d0cac85f6487ba17480ba807f4457f15188a1408e8932261fd60932865650f3a17480ba805d510f487f482f1218c90c0218d21afc86c1433a819e80ce8068209669ed18200a1265157e85e351b4a18d40ec0078003f601ff81ffe07f247c7a1f450b940c2f0326850f029f816640945215c00ad81ce9439c21ce50dc006e206f701c540e5a0711025725a6909ca04e60277010590bec86432cff065551a228d711afc8d7f4360a19d419dc067a06d781b700da4147a0cb9235305dfa8d5c0c6697151b3f05e245f7817e02b2218ca0caaa34b4c3ba19d40d900db705dfa4f511a2c61e00caa8d9f031a21874177e9c1f0cb905e2519f817b50d86977d0d890400455fa1789131c098f026401d240ecc079b03d101e941e9e079643ca21e7545b005ca061781934287814fc0b3204a290a3007904229013f90d388cee06bf85e18200212610bc4a27c426302638131e04c8026481d240ecc079803cd81e880f4a0f4e07a78203c179c05e9117f221fc09d286964697a1a610cea0678033d01a180d780681035681b000d1485ca456422d80a3a08a70157e865543cea17851afc8d7f4360279bd0cea0cee033c021b81b5e069c035101b240cb89c4b02a701e410a300611031a23338147c0794429e830bc0b9415ee3a6705e14360219e00d921846157e85c405c701e7514fe0c2f0b47057d82bdc212c0b3205a580f24a2c3115ba1b010d828678033d01b240da489f6080285e3431403cfd161e059942c081600082c85f64cfa82738b3f48a7d0cea069e035e063f428642afd0cd4229d42e202e380f3a8a7f0617855c42d1c15f60b3205a580f2485580315814310d3c867503640367d13ec8a6908801e6f3a73228f02f0a1b010d8286c2433c019e819ee06c903690357914041261096205e14a3a035f90d8086c1433a819e00cf4067e036481a0808c49e9f44fb065542b3233780c2218ce4498225a0e9c889090bc48655431b031bc0bca0bcf032c0895910fe187802002126119fe0d0f034901a580d4206ab023228339113e045204af812c4147e091f42b32134c085418dc09d30d7e50ad219d40ce84b363a720611112904b350cb419d10cec867506770367c0d7a863a0d9086c94365219d40cf0067a033a01a040d1412cd431505e250fea4b3510fe0877033a219d919de86794977019d419dc0678033d033fc0d24069b035081aac1abe06b806bf01b2c1b3e06d406db81af40d1a069a06b701b640d40217c5101018c917de057c110d844051074195508da054a02b32884d199c062002688522832aa19710c7c0aae028d0a3f82690881908a4054c0e25a11890acc8a0e13df0655431122efd195c2eda0bc486010a94264150a9c51ea0930a15a09238865d42f68736080285e342650132c0998074a076701e680f48079143c9a4a09281c07084370107a83d8a53bc7bbc57b8297415f60b4b074cc3dac19100afc1b9716ef0499455fa178d095604ac03af01d841d5e874d43a5a29fc281c0a9f0a5d013500a0a85f650a0197b824c2195542da218a467fa1a010d0286824341a19d419dc0678033d033dc0d0c0d3f035201ad80d7806c306d781ac00d7206cc036481ab80da6111805dfa86b4123e84b03b3d0400424c217890caaa16310b1214640ac004b102a6015380cb8866e0336018c90b380bef0308a71090c0605a04295968190c3085b443148cff4341a19d419ee06bc0369818cd177e865543370bb6824c2119142be095f123f0674433b233bd0cea0cee033c0367c0d7a068d036c86420319c19d10cec86750677033fc1a1e06ab068701af408c8a0ce44af812c43ee24476093086554687a1a250cea0678035e01a040d5a1da008c9054a02b3219553b3a2efe0800846450672227c0854103a0800849846bf21b010d828675033c019e80ce80689034101191419c889f04af810390854247e0ec48a76317d14d20ca50538029d0f7e8200212490926842a365910b70e650bef0c6520ce424924a8c340c1001093085664355a1ab90cea067a033a01a08419c8464425c011704012103a287859920e38871e437001b940e780e76372304985067225dca46c100509328abf4261081a5183e060e030801fc80eac0fae03f001fc40f3c0fdf07d781e740eea11184361a1b110d8a86c646c7219d419dc0678033d033dc0cf80cff03420343c0d2c06ab06af81ae01afc06cb06cf834380d4a06bd06d701a341adc06d90350033d8419a078942a0083690a720a6f03e1a1f3539de17f902d80495c329e04644ca4011e02c880495442f81204082c84ae44170257822b483583afa849842d8174d824c2126841a484b141a320d00acd05b008c906554ecea08482d80463820022afd14ec20b4429f014f00f8687cd505d875f508da054a048fa159911fc18c0020721340274c11f80aac091f42b32147011bc10e00a55143c1044282110bb206554c8521005093086554258015280962054c02a70247d092687c347af2197108f805c602ef019b80c64859c0322018700c4485a042bd015f1105c04164218881b133ea84d905ffa1cc10e6286e0037101cf00e7273b63afa92b40b1d8820c0b602efe08028498432aa1764097804ba02ed01599123e865c46470152c0f8685190239a1910303e082e03e6a10590c9a085f0218819490b8694d80e710abf4ef5216c03d9007f203ab03eb80fc007f103cf03f7c1f5e079d03ba87bb13bf00a7f0b47057d83f4020140231a33fd0d008681434121a0d0cea0cee033c019e819ee068b034881a640d3c06cd036e01b240d5c06c10369840b540442037177f0556055781f350f72864d3f5b0498455fa17890caa92d9425e017680acc8ccf02a68152c0c648f5e44f701f0d0c020518026a018b109e689b70a1705e242b0815880a70048c03e6a12f50c9a12d94fd6851e80f7286114300928b8200212613f52889e0fdf08014205a8977025c011702eca8400420d8247d316c1a2608008401455fa17890bc686554345a1a310d1a8d1e433a833b80cf00cf7068781a841afc06c806cf81a940d7a0cef06db07f650914041b0207210980856045d020b21ee508400a2f0279a139009c405f643e6a2fb80c2286020297264245dfc100108028abf42f12178d123e842a0207220b808a0041c020b23d79086005180279a135009ac07c342fb218002a508bef02fc018c90a44854b320b0400455fa14e00f9a864d0fd681ee508bc045d0816a1a350cf00cef0207211401ebc85183e5b0abf4517813880ab67aca09308464467fa1a090cea067a034581b042e9840b609308655424d07c2c3e8a8cff434021a050d0486750677019e00cf40674034301a640d3c0d3f035201af01b5e0690034481ab83e9c1f6c45dfa7da43ec80400455fa19550964891f42a6015380a94042a07af219710f868519047fa146009a8066c0b3d04f382002247d0acc842a055708ff85dfa7d8c3ece8562024704b2824c21955123e84b032150abf432aa1230091404b242a6015380a940f5e44f7019710f868519028c019b0290e04d403dca13cd09c4167a0f9b0498455fa1955113c0452025882efd1ebc85183e5d0400424c22afd0caa846342322227812be045202588227c177e8f5e428c07c810cea0d0f035587c88081c8676467701af432148abf429d014e00f8687cd454f813500c9a1e214279a1388f52c10013dec100608008401432aa19d00d4806bc020722ed9084c042a02158117419be066c020b21ee5084004f3427101f350a7014ba08008401424c22afd1afc86c04360a19d40cf0067a033a01a240d04046342322257c08a4089f07af210390a300426021501174082c891f43dca10800a7004f3427107cd8f72217851afc86c1433a819e80ce806823da311ff0231a11913dbc8d7e4bb11ed9824c2178112ee1e74205b064d3d650400424c235f90d808675033c01a2c0d127b3208c684644b621c0683812730832a440b50970045c0d960490820021261183c060d05c707af90812040a022483af8eedc100109309e280f4c07acd0816040c02330233809209c492d8b1e9e3d2f04014a7e013cd08400416442f814d50e2a8716437001b880e70073d21550738439ca1b800dc40e0e0384997c831588be8200217890ae805750cfe0591836005e183d09db08f31879d00bc28d7e46bfa1b010d8286750677019e00cf40674035881b0c0d0a0689035a81a0808c684644f3b87a011e5e5b16080084984251a77d4097018c44248214e8083611ce08009e7244079c068964868b8e000632824c212680bc2849846bf21b010d828675033c019e80d0c068903410119112be5b0a0800849842f1278b9131c04c8079781014101e124746bf235fd0d8086c1433a833b80cf0067a034301a2c0d4806b1036b036bc0dbc067d034e01a240d6a06820231a11913c80849a023716c2824c21955094696b604bb825d809700c8f0c6222c380ac40591457b01159388609fe432e218c4338412610caa9d98449f01964213a5b160bc4865542f5017ac0cb4065b077f1e0b855fa178d0ca49ce943208190c0ae014ba02fb21398279c35fd0d8292a20677019e80d98068203690188808c68632422f062c82f0a35f91afe86c04360a19d419dc0678033d019d00d16067d034481a0808c684644e03040c525447036157e8a7f2bdd14332d8b0400424c2128d097404924248214e808e68402041f02c382c8c2afd3bc687a807df03ffc1e3c8a7e2b5d0400424c216c03bb484090205011240eac993c2d8b1dd303c301e300f040f0f03b1076a43c4c2afd14fc1dcd43b283b780efa56ba3b8c84c603cc01e94ad74126112be04b10a431db00ed6215040f3207d307db83eb92ac296c54371a1b0d0dc81cef0858219d40e7c0f7f4355842482b108a6e0ab407c983f303f7d20ba91082d8b1da843ce01e79183c76622ac28dbf437001ce03b3807f139d7045c0b1c840e825882efd0acc8cdf176d0c1e0ecc21f540fd2510e093093ee4b62a1b0d0d8886c5492b819d419dc0678067f835f80d960d9f035e81a3408c8974c024c219550946845305dfa7000176c863246570622860f818380c2007f203ab01e740eea64c60bc6865642fa017d40c6a0638031c83afc1dfe078107a781f780fd607fd095e075250b6005160261012613a8607f34b62a1b0d0d8a8d8e4329219d40cf00cf7039c233fc1a1e068d067b01b801b7e1561078fa2e3838b693ee423227018c74416c4e9dc13080b601d3e078fa14583a849d3d2cc907f345c71d3f894d05e18dee1b2b8ab0a36fd0dc04ab2161e057e165d0b8e0bc305d9177f05b10587859a855fa74282f1c1005157e85e34e94073a521248673039e252e80dc0070238bf040142f1a1ce138e639da08028499455fa112c089a074d43a5a146009a80a9f2a1b0abf42f1a15c415be164446f721be10dc006e4038101ce01cbc04f6427aa194d35a2195239fe85710b22237b90df086f9437001b901b9c0738072f1c918e558424839301ca202f1a1bcc0e701c9e432a21be10df28643032081b901b9c0e5e2f6f06e3486c1c9888491cc7844787f087d7943c844787f3832a26b80e644178d0cac8618030c818680cc805f00c9f87f58200a178d39061cd54370036fc0e5a1cc8473b21b94e38410050e040738027b21951399089ae02920397d092c8dce024201b9820b471f02f1c19590ca68654432481904332c1b800e78424a0bc686564e480723c0f8687c00c0b050f0395886f3437b256890dc00dce039e039dc2124065343248192ca15c5fb4200c1cf10e7c8e7e437001b901b9c06f3037181be4e4f41b801bdc072d0e2e810050932892e4497a23b808ea4b3e0bc68dbf437321b801b9c0738072f86fbc32a41f19157e85e34e3ca15c039061c6f46dfa1b990dc00dce039c0397ce3e4178d0de686f64370037380e5a0e770329a19510c965f92080285e34e37071bd0de686f5437001b940e5a070538bf16c9080305e346dfa1b990dc00dce037981c080e700e5f0497a13d9135e052402fb2192c329413d9216813d60dec8dce37e306c34362a19d40cf00d7e0346947782f1218049fac178917de05fa13fd07d94d6307d88477811d89d3418803344153008a413fa28c61b0e23fe11920dc006e506df81c14945418809ebc17890bda86220300863282f121955386a0632431002fbc0cb885ed42ac13f582f1219550c6206010315817b50cb885f802a68668824c212e00972170b08c70400496a040dd09d6841c08c904004ace24b5037d4639e2e261b62157e8f5e43dca1f350f8698e502ad81388153e04d402892141531ba1c32173c05cd0f1305cc02e5078982002126108c884634dab8701837f8128e08008498444f8257c081c842a09210498432aa19b812ee2eda09700456420d84908845873e855fa6b1437b68a9f0ed1059445fb86348322157482f1a56890c8206432f6f0abf42b682b7cdba413ad14de042b09c30abf429d01dad153e0c2f376f06050b27065546d7851650ab0197209a8149635b4491e157e85e342ee86b140ed09b9f4ddca2e780ec68538029d01db50ed68518026a014950e208711437001b880e5a073c037f01c0c0e30073908490131409e685724273014c00bec86430ca10abf4dbba2afd0bba0489029c014e80eda876b426a014600a4a87104388a1b800dc4073c037f01c0c0e30073908490131409e68653429805728d9486cbc368a9b710dbc22e380eec9b8d177f0726472721b800dc4073c039c842480ca68654432119f5824c219550bb21b7e0777a66140c688633461f819b80cb886d849ef233b812ee5c4a0afc077942d882c3c165c96880b810abf43b1a146032728abf42b8815a4d67c2afd1afc86c1433a819e80d16068203690146008c88634444f018700ef29b570777a6d680ec69b3003bb264e50ae2056934430b8e03bb22c3cdaa4126108a6176b094705e342bf016c4165c871c438ea1b800dc407280384839380b84850545bba2ff8cfac1261157e9b2b03bb217851afc86c04360a19d40cf0067a034581a240d0405180231a11913660849342492257c93bc659c3b1c1710365605c80eed041b081d1a114d1699c88d6e01dd9363685c402f0a35f90d808675033c019d00d1606890d7182e7c3b1c6c110b8c0763455fa178d0a30088f0aa7267310de686f64ad122ff80dc00dce0a9e01cb40e780e77027aa17d9212406090ca70abf42f1a14600bc28d7e436021b050cea0678033d019d00d160689034101b4808c88634444f0187035c60763444785539339886f3437a2568917fc06e00371055241c1c070930df0498495a12ba84478776832094ba84bb819b82fd0128e0b8a05e146bf21b010d828675033c019e80d8606b50369106585ff15378370071082da069d00ed09ac5443705539356e9a3d2f8104e60bed057e31bd0400424c2495c3540113546d7a1b651b6c8675033c033dc19fe0cef068f124c820021789353017c00aa7221b8111e125703bb26a800c6886334813044d5187c0daf42f6a19d40c0a0cff06af81ad03404164a0800849846cfa1b4d0cea0cf7033a01a2c92c456fd0e5a872e437001b880de60710038b0553910dc09df0278014c40a4a076d43b5a1524350406334903018a02db61da609308d9f436921b4d0cea067a067b81a2c0d5c068302b3211910aac0452094706564cb781dd934429a2e0777a56fd0e5a872e472f21b800dc406e4037981c200e4c070d03948383c0e7c154e44370277c09e01a4d4369a33dc0d06046342322116c113c07794282a14010c4a04f94332a3178289419590c688633430e018a00a0a8501427ca645d347e8640064f01995176e170616ee85a516ed15bf4396a1cb90dc006e2037981c400e2c154e44ef813c00a62052503b6a29b83b5c1678d13c10011b3e9985433a810f4087243ca2b7e872d437001bcc337e84f02a9d05e34ce5267e82bec168e0279a65e10dc407310cbd867d40bec8653430501ce129b0170a0bc499ec42f206801080086d04368a1b4d19dc0678067b81ac00d6a068302ca21191083a15f60bc4863343028164d0d6a90fd0bc304d60cf9a1b800e70065342f1a5a38a69c178d0e50072d02fb2192c0b84858d0ef304004ceda367d0da286d3433a819e019ee0674035a81a0c0b2885934231a1191083a042c081d06344319a4b240bc486554361836bc0bda8bf7030e816510cb886b5433718b6821e93e08aa72408827b466c0777c47f8369419550c6886334a3a830fc336c8629032e262b496441bb40de60708022d055390a0a886e030e0661431a417890caa85ed4c6321b0d0cdc51820bc485e34be00553910dc1985031a218cd28ea061c061f818a0238e07694cc62277809ac1995437001c300e5a051242fb2116c0c0004634c9d85ed82ee81c680e4c072c039c016140ca885ba432005d88cb521b8832f0872d437001bb40e1065a20800849846cfa1b4d0cea0cf7033a01a2c0d06654609f214020c48058303210bff82f1a1c0c0e7204f3432a2194d0c1252620ed6864416ef19574cab21bcd0dc0072d20d106ee038481168282c178d111e154e4379a1bd50dc006e5039401cb40e0a04f6427aa13580bec8609030505c28be00223caa741878187e44be0c6895920b4304644ca50463820021261297c159c4232258e408a6442a1bdc86f8437ca1b800dc80dce039c039781cfc64b60fe293cf42d887f8823221b0d0cea33fe08028499455fa1054119e046802a005f0024ac17890fc0102d497105ed855fa178d0a805f12157e85403009054a094705e34814816650ca886534321018202fb42afd0aa4047632310655432e218891b5e86750d970bae12dd0dde0386957e82ee04ae823004be82f1a19590c3407f842d892c7832b21cf00e82546620d859120acc8cdf31d7065548bb863fc0caa865c432aa19b8a46c1ae85c7c2af8338c32b8316498eb177f0d7f4b7606c182f0a51d01afe8634467701b30311415002c84162c4814a3979302c86e4037c16448a3a0634888f049885db0bbe826105e184bb84a386bf2638095442afd0f728a2e1ebd0e5f485a8416833a819d096a416c42cdc1b8038441001081c8674433b219d419dc0d0f068718c0820021a2d0d18868d433a833b80cf00d0f068701aa819de15ad020721078c604178923861956092496c30bc1073c039c9550848fa14a447fc10010930846604670247c3b1424b921840483082d067803600bbf8319a19b85dfc19550d5a06d102b32333c31a419d46d7c19550d8686c5433a819e00d560d9f036c8562027be18d20bc4865542f5017ac0c6a06360637031bc0cb4065b03b003ef80fd807fe07ff81794179e0caf032c061cc310010314345a1a310cea0cee034b01ae01b3e187f0276a13b10c66973d3059179330f706ce30fb048530810d2e036817808c3b060b130860675035e111d8bbc85cb108a648060930896f024d05ebcc37413e4281c126130d49789025e0bbf8c16219d40ce806a40366860cc0fa284850326861002df60f8f4c23233b80d440d4f0366061202ddc062202b3218d12e9606d1424aa19e00de68d2f0370013b11c3c071504db8146c29a426780a9228fa08008d2e036817b586bfa1b052dce5bb2157e857102b4859111bdc8def437c21b800dc406e4039c01c581c3e60ca304812620c9a05334328a191028dc58b1302c56fe0d2c06ab03658367c09da8566431a213f03114607d300a04ba031605230319c1558296410050932892f4497223bc08ec0482024210178200a12650e5a8e5e472fa1b800dc80dce037981be00dcc092f449721208090817e9095d04e00a1704dc0a570401424ca178d2c7617c00497a24b911de0476020b21200be74178d0de686f64370037380e5a073c073b842480ca690ed032605f68497a24b9090817e2423a04168345a426c346412140c9a439e0c8617da0aa6199608028499424101210095c97d9082d051b0a670d7e4b6906c186f721be52a6c86e006e701608acd412612ed69754034125db42b3412b91bdc86f8437ca1b800dc80dce039c039781cfc1092032a219080c805ede0bc686f3437b256890dc00dce0321019000e5a163e0bed062c0c6504ed4276218cd09a0062c426e840e8200212612ed69754067fa1a010d0286824341a19d419dc0678033d033dc0ce806cd06a7834bc0d8206d30276a13b1177e8633425e018b10acc84dd2de3178905dfa2ed90d7886be433a819e80d2c0d9f06cf178086bf21b010d828675033c019e80d9a0d2f0369013b10c6685090c5906750677035f80d7a44760c42102646cfa1b410cea0cee034581ad80d72103142ce011542d1419e80978522a080084984b1c8118d12ee045c05dfa10391afc86750ce905e3423b024bd0de686f64adaa1b801b9c0642032001cb40bec95bf2c7d04984357235790cf40cf7034101b0808c68977177f04004200a126508d608ef023b01481095c9607037c210390dc8042603718416820021a310d1a868e4677019e00cf406ce0677835bc0c58859c026e81039107e041c0b410cee0ced0400433a01a2c0d6c103142ce0114c08c886804340a1a0919dc0678033d01a4c0d720d2f03570168109da8566441f81528b7fc19d40d782eda19dc06bd176d06f8437201b8c1cbc15610adf94a78200235f90d828675033d01a440d0404bd42312213c970c12f50cea1a460800840e426996cb83e8a11e00c880485032695de823c019102bdc15b50ab0892f82a505668b03840e82b32446433a41ab10d5c8cee033d01b300da406220c6906c04360a1b090cf0067a067b834bc0da40d5e0276a18d109f8159a0e5c8e5e437101b900e1a0e0f027c0a1f828e8a9e8216840e833a819e80d1606820818a114c232410d820b443f0200419d4345c24bd125c88ee024204168a6005e282f0a43f4344c12410926853811ff06490ce30dee4a9b21b800b00071c039301cb00e70548e0a700400424c21789131e04c9079781e8409468556023f052a833a9005855fa156c09c404014afb019342ac684f3421001059121e085e029aa14491c5c86e40e1d0abf432681570121c14d608028abf42f1a28bc09ec84f542720138ca0a42afd0e5a94ba4370019cca87c160420b4536038e41265157e856a02ae815702a0812ba0af8840211ff08f60a5116724a08157d826f023f8296c1001080289b70218014b5082c88fe0417040e82f1a19490ca686400321042492974073d42fb21b880b1459960aac047e0a5907340c17040144470111020b410050de686f54aa4a1b800dca058006df81c140e3c0599427b2162c09b0105a0e048705437001b941bdc06f50b2204a14257436fd0dc686e0037201bcc0df010bb424ca4b0855fc4a050dcc962e2c770b8f0bc10656473b839f8a63c2afd2c70178e08a211921b7e86e64ab8a42c10dc00dce0339019200e700e5f29330dce072f9029855fa178d2c3684c302410574d125c8642032001bcd0dec94ba0370037380bec873c073b94f0824ca2afd0bc6960d4321019002a6c14ba0257217d909880476032584398497c1265157e95d342b881310ad2457b8ab0c267c09a02a7a14dc05490acd0abf4242819340ab604e2029aa1c550e2c86e0037101c080e5c15bf2ac707024382a54f10dc006e5032101cf01cec42960bc68dbf4371a1b990dc006e406e701ce00e7c0e5f0849056fc0ca69571432a21920a4c4555824ac2a782b341265157e95bf482d23979098604c4037201be02574568820e856aa0bc686564adf056fc2b8a86e0039e042480cca86490a7e052cca4b4178d0e040738027b2194909ac534e2048178e0cac872d472f21b800dc80738039f042482b5619960bc686f34ad121b800c2c06132825148b0d05143c2ac304de026e855a832486518200a50f02b44431620be511a157e85401e3d06544a3584ae8379a1bd90dc00dce039e039dc852c4b50231c4ad4388c1c700e700e7e02cca424816fc194e1c7c8dce0e0d11120da1065546cfa1b410cea0cee06d781b700cd0197214bc29de0930865542a10150c2b341001167e841d0b4506e0032481cf0332c11842894178d0e5a073302fb21628305c2e3d0da286781aef054b0a3d0b76432a2503c727419591b7e86e3437001b900e70073e0332a4248a85c193086b41934a7e4555c381c193429f80abf451795408200a11140884105a19dc06d5036e031f83344138809a813ce0e7286e20e2306f3437b21b801b9c073c073b84248328c4b8c276c1005093288cf0234012583b1c178d0de686f5437001b940e5a070502fb2139027ac138827ac10010aac05382a5905e34381253f10dc0064b282506090bed05e346f721be10df286e00372037380e700e5e073f14f1823f014b9097a842b137f05e242f6a18450d8686750d910599455fa17740c8406544329219cc0b7a05d82a3115170bc706710ccb06420b730702438321b801b9c072d071f017d90b0016660c8007380ca904f64957050083200654832486658396a52e90dc00673039c0653832b237b90df286e006e701ce01cfc149c193f07024a49870582f1a19590c70142843df2194909c60e76481084f582fb24248a4bc100529bc14c4431202bf809ac04f6481001c0d0e0c86e206e701c841c7c05a842cca22bc972413900c96058a027aa2dfd0e0486e00e510624026b013d9255c14060c9617da28521c7a0bc68656438e21c790dc006e5039681cf01cec05f64332a42480c90194e0bc685f64a2fa526c396c30780c1a17b6223090da25a914890e0512e40b3306564396a39790dc006e4039c01cf8a55410050ca690b0073b21b940e0a04f6427aa1354858c42480cca86490ca705e346f721be1290486e0037201c081cbc04f6427aa1358834c1900332c1b8009c642020ca886420bed064b0ca7148e0bed0abe0ccb05f90bdb06e0037281cf01cec42aa0bac19a609ac13da1afc2efe0da4867a03608bbf83700715823c896e831581560286c12650fe807d8095d040146f721be10dc006e4038101b8ca0dc135420b417890c3a145a0c6911770bc1066e0bc1061e28d50d9f4369219d40cf4068b0360845dc2f0c367d0cea4b66282037ba183c18d20aca11774a308633835b01670a3142438299c19d4687c513c2f0c42f0345c42d82f04178d211405f6427b241fc396c17e0334419550d32069e06d7827b80cb8862b0a19062b0cb9059c433a86b682f1235f91afe8675067701b0c0d7205ed430f05a2827b213d509c8422a0dc686e6437203738a1ac1b8516fe86e20e530dbf4371a1b990dc006e406e701ce00e7c0e5f286512c90d8705e3432b242c12124064b0324819510bec8c7f0ccb06e51ced040142f1a19590c70063903da219490e708e76437001b941b7e070508fb8416837001b900e0406e3072f013d9082c84d80bed072d0bed107f09ed06e00e7106e20e730abf4517814603d54100527fe0503420b21c2109c606e0038605108371070982d0212c90b6a15f2157e8dbf4370a1b800dc4070803868140d159c14460cf41b760c0419c2157e84e202ad813d527a0287e107c15f2080085e24306830780bda86c346c7219d419ee0cff067b0118908c6882f021c840e861f865c86d7a1b650cea0678067f833bc259a118e0a9a27fa25b4118e1a3c128e0bc486310334217e0308c41fc38644a10258e889e095e04d6c27901e3a26f2119208028499455fa172c275207b2445781160276c84c30257237b90df086e0037201c700dc613b4082d13a609d9a162c9d3c10050932841646dfa1b8d0dc006e4037981be0217a24ba09f44e720a3214b60afc2cbe08028499438e21c790dc006e506df837b80dea106b082d0499455fa4e4c26e484b3026181165095c906c0ddb0401424ca2afd15fe0422045704e1d098604ae46f721b800e384e0e125e86f5437281c7822342cbe0ce88cef467b219d40cf00cf706cf81b641b1c44d6109c118a0800867406d781039226a884e25b9057e02e704dad0dc406f4038e84da8597c4ba024cc10050932892e4497a10d009680416422ca36fd0dc01bb6086613d60b36892f438f21b9437ac13049acc373871f44c9c268e07b2445781005157e8518061784a450e388e3e4370037381b7e0706020b213d508644bee09f4134209778119124ae47d608028abf440f0108c08c89257067fa1a0d0cea0cf706d781b4c226a860c0946a17340e38871e471f21b800dca0dce0380039d80e0c1116487c84f6824ca21dc10de12cd433a233bd19ec8675033c033dc19fe0d1f06bf0367c0db20d8e02312116c260a88af045701ec9226a860c0946a1c710dc00dee0257225bc202685e142a60123425941005157e92f103d921460185e128d497d81c7120bc105a08028c2f0946a17341c7c8dce0383013d5086a12ab0ff104fa089aa1830976c1718965412650afc128d438ea1b880ddc0721022ca12d82d34162c20b442e420044018362c20bc207418a80c5605ed430e865c823121b4d19ee1a0e093086554345836bc24b2128e08008438021e040e8390a1b8838ec41a820b41b803904100110ee086f081d0674433a835f82f0c15f8169e8721437101c74948c130c098812ba0802892e4497a10d0862429fc55fc19b832e4128d08dc124e08a411920908058b0b8106e20de9040042e30124d092488df023e840e8384a1b88381c1ce032941669253616b20dc01c8a1afc867503618446093f412490cf01a2608008d7e4360a19d40cf406740341125d887c072286bf21b050cea067a0361836bc0da444d6092484ba0bc10c2f251b0682433d01b04923c15f80b9a166e0c06143a080284f6427aa26b809ca105a08ec24be10dc04c224e1122c157f040142230110c20b417890d8086c1433c019e81a5e06d224ed04b8094704ec4276a18d10c66860602fe05ed8200a1110111c041646dfa1b800e3807200922a227808c88682433d01b040afc05e142e2030bc22342cba08c68464422e011402074176832e41a0c92641001093086c34362a36390cea0678067b833fc0d1a0cf60231a119108a0045222151118226b05c60bc3070821ff057e169f0401449721bcd0dea86e00372836fc1c3c0715038281c78082c882e0915048b90b5c0b5e05af81fd50fe28aff0b3705700ca9111c091407f18282215b02814144c0a2a47e223fa920203d92485508008abf42f121834183c05ed451781b0d1b1c87bc433a833dc09840cff067b1209826101001157e8a2f03de248191b3e86d3433a833dc0ce806830207211740872118e0c688633461f018808e3c146055fc19d419fe11920d0490fe0bc3119b42b2015840ac411f603d92135427b446fc8f7c33fd0d068675067b836bc0da644d6080091d346cfa1b410cea0cee033a01a780d860daf036e0103909ea84f648e6826dc135c07bc47c7246850bc486554315018ac0bda865c461f018f0334418d10c668c3e03100471c0f7884f5427b21388135c07d045370f8e82f1219550c54062b02f6a19710d8a86780db3040042f121834183c05ed427aa13d90d8686c446c7226dc099c09ae033a833b819ee0f8e467f81a6c1afc0d9f069f033d814dc040e43e8213880f7891a0431881174287427f90c6485080231a2c7c2f0c178909ec84ce04d70135409ea8f8e428d81ec9136e054908ba21834183c05ed4361a1b150cea0678034d81aac1afc0d9f034681a680db2117702b3245ec13fc8632450789ef832aa18800cb88cdf177f049844bf81300251c126122cc897f02600128d0d16868d468f219d40cf00cf706cf81b141b6c44d6080085e2432aa44b50cea0674034581a641a7e06c306c7836bc081c9135436821b4919dc067a034e01a880d5c056642aa044f8228e8c3e0310017b50cb88586066f0c0e824c241f913fe89ef42aa82abc0a3404a344af851e832aa19180cda0533032e21f410c40055504f7907e82f1219550c688633461f018800bda86290cb90498432aa1aac1afc0d9f02b3218d10c668cde0310019710db08cee05dfa1af409782eda176c2efe0b020599458787f8833a86ab82f12183886342afd09ec84f4451789cf867706b986bf235fd0cea0cee035b01ae40b38168a0946845c081d10b60d870675067701a2c0d6c06b90251a167008a6168221f42afe0cf41b060cf01b0209d4842809db05520a070570218706e00e3910ed0849019510c863dfa11de10960ce8103a125c84364379a1b8037541959212406544329a31fc0c941996125c86f3437b21b801b9c073c073b90aa820021789137c04de02f6a10391b1c8cf719ed06e4039f109282f1a1b9921a20dce072f85f6832b236fd0dc690b0437001b900c940738039f0199518fe1952183e17b6125e88ef082d064d0ca704994497224bd09020474095d0482095d06751b3f048502e5892e821d010f820741b90385419d46bf43738373426bc135c05f644e7041686dfa1b8d0dc006e4039c01cf82124194e0bec84330396a41c84974424832a416702d0c17890d3c06c302f6a18040c0614320d8686c4433a833b81afc06bd05db05e0843b021f8207415990cf41aba157e86564339819c8332c367c31a426b8135e421a0dc8397a080285e3426a81358082c85f643732373872fc1b80396c19d4361c1c0827ac1b80381427f90c68869c467706d0824ca2afd1bdc070c02572157850f4121049741cb50dc01bce0c54063342862367d0cea1a7a0dc037ba125c8480095d09ce0bed05e34617018502fb418cd0bc4859442c9a2bdc0c0a17b609c613d60dc036fe0930865542e88bbf824ca178d0a820edf03cc81f500fb407de0309818580bec872d472f21b800dc806f3037c024b9125e8482023b04ae824c217890caa8633431a240e917ee05ed431482efd0ba22eda0bc4859243028b0e82f1217b50c0c04eb4276214e4269c12610caa865a032d84a3824c23f7c1f5c128e0a802afe0bc68615030905f685af0188431a418580c2617da0dea86e50e0b05e346dfa1b990dc00dce03810397c09ec86160bed0416425721b8d0dc81be20800849847db81fa41fec40260bc68656430c0186c0a021eca081c84a34677a19e0346c1001093086740345810390fcc128e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14479 18574 == neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14479 18574 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 78, 86, 92, 97, 106, 113, 120, 128, 144, 169, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b84 b106 b107 b124
