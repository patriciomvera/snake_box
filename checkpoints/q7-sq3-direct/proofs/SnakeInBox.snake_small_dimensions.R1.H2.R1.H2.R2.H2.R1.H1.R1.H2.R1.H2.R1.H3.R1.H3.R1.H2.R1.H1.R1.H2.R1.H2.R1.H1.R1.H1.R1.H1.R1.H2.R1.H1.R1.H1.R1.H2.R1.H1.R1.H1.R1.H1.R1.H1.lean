import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 1187857)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 1237015)))) (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))))) (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236565) (leaf 18143888236557))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 33537051025421)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (leaf 103915460059277)) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325524299827) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 100617327796375) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67623924949019) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 130306960662733))) (.fork (leaf 130306155323533) (.fork (leaf 121509793800333) (leaf 130305886822541))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327403610133) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (leaf 65426915254295)) (.fork (leaf 65426781003847) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212113) (leaf 141302345490649)) (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345474265))))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946225))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676543674628493180980)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337)))) (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473223))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4555191)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 12214255627)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 38656098346)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 5538369) (leaf 5620389)) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 48995361355) (leaf 6062811)) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))) (.fork (leaf 54633194075) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10010a6a8fff2a312205812de075203bc01e481e4c0795079d01e790f400f47259803cb9a5a284f6076b33f8da462096ea3a704004483a14d51ffe544842050118809100e9f077783bdc0efc0f0e03c423c580f1c52d1427b01da59660096e03c033f8d164e05b802db53b387ff950fd1e4e07b003d881ee81eec8f7a2960d06ea9b5216b8a6505439449381d6283843ffca8668efe03c4a2dd896601e060a6a8fff2a1223e3c0f900fcf43f483f58a5b084f60773225b80a3452e64593d3b587ff950810f948b7697e1053542ef232dd1ffe53872a04a319818ce0634031b03dfc0bc40fda6968a13d009ea04f6029f029bc0a78077644b70eb7865743ffca7a20fd707ed83ddc0f920fff299001f510a340401429aa3ffca46484f629eb03b9d9d204cc9684f14ed51b9c239406fd01c241c2e0716073b839ec1d1e53e11d072299c0a908529024aa22b8117684460272c732854301514a7b0865c44d313ad1198c04c227714eba826113b8a76c414d51ffe04f60773b14cdd48c14d5a79487b207cf14b4509ec53930edd053569e023b38a5a284f603a6a25b89660075a492553b6829ab4e410f8052d1427b03b6d12dc4b3003da22c9c0a34509e274818e18cd4911bc7700040145df34e857400098604c39403570ae082742f8a3738159e071a038f02af8573c1005177cba002806a37380e0a071c038f0137909a809a702f8a209d156e675212dc051a24babb7c829aa2dd8096c4b3003ea83ebca55084f619bd506d85df219711ffe0c2f061b030dc18740cda07cb83f780fd8d36f03baa25b85ffe8dce037312cc00fac8b270c70a37990dca0708318f0535427b149a916ec06110fad053545df219711ffe52ee299aa2f6817b605ee0617830d8186e0c3a0336033680eca078c07cb83f780fd888fa025b14d3d09ec0a372591947003eb41dd5966007d6459391cd50af00a3723568bffd31c299ed06e701bc91bcc86f4597381be40e34071e06e381b940dd00df7038401cb01c5cdfe20a6a8fff2994a1d801e1e0f3b07c781f201f9e8fd6296c213da973d4c9d0f2d31ce0802d323441303bfa96cc3ffca63e07c9a5cb0ad698910535697f94c24a6308f9e03b7213da968c14d5177cd30f45ef031980fdc0eee427b12c8e812c14d5a5a284f6076f12cc09fc63b7e0a6a875803b203b3c0ed0074e427b14c00a1383ada0b214b4e0802845904b714be508220758a0c5040145df34b90a4d252f243d903e7a974d4bc196601ed20a344b30a5bd0751075783afc1d8e52699885051a24bacc46a66b12cc07d3c1f2a818415300a9a0f6603e81336115ad2fc2194c0faf076fa25b892eb30e696614b4a1ffe0760078783f3d1fad4b4698cb4b029fc61e06a5968f3a07c781f200fd007eaa48b04006963a20580f2b489e0bbcd2c042f203e7ca5824b301f5d0ad6a0b50400695e210241d5f48860bbcd2b645e301f309660505a0fab52b043d903d98966007b445bb501ea95522b5898804b3042a481846938d4aa10efd4172a3c85273460b942700f824d7842d7014d58a0e929e45bb812d8335c8688051b81b291b2e868e03480359c1adc06a10c65941b5253852854805a1d191d1e874846e3837380dd00e07039acc03829aa1971752c8dce06fd03a3ca12c1962452b814c014ce0a6603d4a19b9092a8514066f01258ca9d49a9a1381f060a6a8ca6293421450144c0f4f425b48f7a9335265856b4fe3829aa1a2290a4249e83846dac1ffe525d43bf03c380f108f162598505c8200a3ffca4aa8826024901e250f184b30a0b70bbe432e3492117b40bdb033601e80966007d66916a28980a6a8a2ea36d5244479d01f20966147561ffe522d4513148f90f2a52270f3d5237691d23abc70154882a4704b30a0ef0ad6a1390fff07ed81f2898908ad6047d51ab87ff81e7996600b271e5d0fff29129487d0f2a079e43d012cc0a0b43cba1ffe0eaf03b0a3b1c9660505a9885521d43bf521487ff94861a426d21445bb0788a90a23c5896604fe3a4270ca6a4230ca6262003ffca3e68549077f01ec81f1e07c947cb83e78a3e8896e28faa2b58a3fc8b171602a16b87c320a37687551f642d7016c0583287c44ca48f864923e63860b1ab016a0b41f06a1041dba966051e428f6a1e300fac8a37a3a50fff28f481f511f4f1ea21ffe509c03c483f3c11f547821ffe07ca43e69425c3e143ffc9fc6d1bd284e016b81eee0a3702dd02dbc1f7cd1961f8f0fd628d30fa782db4c8987ff823e8a38851cb461781fa0a0b43f5e1ffe51c0475703bec0f6007c947cbd09c87ff81fa81fbc505a1fb5065c47ff946d10cb88fff033503b380f1c0f7e284e0fdb832e23ffca356866c076383c581ef407ec45bb1420536d741e21ffe51a627f1a2dd81eef468e1d7e0f0e03dd507b829aa3ffc9fc685ae05bb016e816de076103c403dd81f7c8fc74344142789c2250ea422c939d08a3a04c2052705b9d1b9c0dde037881c001c0c0709070b81c580e420e47072f14509182e19ae427021b291b2e8e07438221c190d1c069006e381b940dd006d806df81a841b760dc6038601c441c3c06fa094e145198e6cbab205431454c0a6a8cb7432e23ffc0fb48b1f218a214e87dee0662467b019b90cea06760282a275911be046e089b065c68a5a1a0019fe09e74289211e011dc11620cb8866e42e90311c8138275a0a6a8fff07ad21452854c1971a0fa50806748144d40a908a670533019b9092a85ca0226011b849fc3ffc150c513007ad31374a6a414d5196e865c44d3026e91c0e8dc707338ee00a21c868e034681b7015de058e0d908e25d14dc053a28850fc380cc4d0f5466f031dc15be066e432aa1a0419fe262c604e0f17916fc16060d3006d104d30163a87dc2c5c0ae0057202702ef5436422e641f870381d1b8e09a6287aa1b710d1c06d10319218c51876062504eb30d004f3c32dd0cb88662466f031dc0cdc86554340033fc4c5885f271190535432e23ffc1dcea39403ed213e49ce8451d0261029382dce8dce03848385c0e2c0e77073d943350a280f5a639b22a189d2009a60b7eb3ad19dc40cc69d75065c5c44a305c335c84e04365236591b2e86cc4703a1c110e0c868e068f01a400d220dc7037281ba00db00d3a035901b881b760d5e06e301c301c3c06fa280d3429d150c50a95d5913b889cd73ad21ffe42951eb50cb747ff815218e6c0a571740a3d699cee3a044df906f266639a1185bb1425ca10e4fe347c7d08382a4d086829aa14548a0a99ae43652365d0d98868e034801a440d480d5f036c036ec1abd0e6e124f41320eb20eff03e8505d87eb507b86534531a22ec73587ff81f69163f412a0a6a8a7a9e270fff0787941647e7c15e282c43ffc0fa887c203eb03e9c0f020fafa0df0765a0cf506c9af14b301ecf4b301dbf4b3003ea814d516ee068894b1040147ff8104008220762682fb2cc016ec3ada96604fe31d6d0b7699fb505a0f01078145bb4fe385bb4dce85df21971a03c4fe345ed030d8186e0c3a025b14020a05c851aa02f076805bb4fd887ff83cf80f9405354344131216fac5030429aa3ffc0b5c0b6f02dd03f1d1f7cb7304537014e8196eb87a67390fc380da48662468f01b81f7bd312115ad408e177c865c6812a2f68186c0c37061d01f59a0161dd69b9ccfe31f5f0fff03f603f6c1f9e4fd80fa90fff07bba1ef80f813c7208028de706fd1a26a385a37bd0df28dc706e70379c08c284604a2f0223dc41c379c1bf45bf608b24c45058fd002858b911750b220b2703bab31149c560a37065313fa49fce8c1717320e1e97bc04fec263ba37380dcc06f9048333fb40f5c8a4e0261099a108e3159a134c416a0a6a8514136487ae894e3364a597d0f3c866aae641ef04c7885df219711ffe4fd84637018e419ae0768078f83f6d096d20d61ffe4f1127e8a28ec0eaa077c278a8f7687ff93f2d1d9e0f1e07bf93c547ed43ffc9f8a8764078b83dec999c3f5e0a6a8688029aa3ffc9e7a84f627da01d880f120f770773b3c751b9c0de706fd0ea4474009d7e0802cf5d27c9a21ec087c087e049301d39117cbde604b701bc91bcc8de7437a2371c0dca0dce037401c281cce073c038401c78575687321dc0015d50aec8541054393dc59e442eea9ed64f8f44b701daa660533f9122e048e03b52f7980a342bab46e70379c0e120716072d039780e62111c423022ee99ef6cf7515c0973f832e2adf0172c8548433c0277cc63419710e620e8f1dbf111c85df213c5136e04d4027422fdc2f8c19711df4048d048f019980cd20edb678ea25b81b9c4cb546f38ee016a2463860af04f5843ab03be81e4d1c229ea0896e03a681da40edc0ed603a701daa66353d34976ec6310ed50401443d810f810fc074e51ca21bc91bcc8de746e381b941b9c070a073381c200e0ae6820802c5d007ff93c649e4e078803c481e781eee07c9278ea37381bce0dfa028d11ca41ffe07da6148931581dce8b1f9c3b04016791a1198119d15029e393c56177c865c43160341c0c10315e0dcd3c4a1dee0f2603d94dce87ff83a780ea8076162a68d2026804636494e41cd66e0410051ffe0b172784a11980f1284b6051bcd9d8200a14d50cb88fff270393a2d09ec4e8e03b103ddc1dce8592028d139d009840a4e1d670aead9d203a9106e70379c0e120e17038b039dc1cf64ee2045da1118111e0827424aa269c14cc09e742a421a009d693b62080288ae022b022e8092a8827676293a8108e40ab7245f0401432e222ed088c088f0413a1255134e4e9644f3a381d0e08868006e381b940cdc870c070f019d5aa2437591bae86ec46e381b941b9c0e67038201c247700100a09bd065c445da279d73c486800272c51f8200a2ef90cb8862c03372ba190a540676274d0c560092a8827445713a5911ec09e74703a315d1b8e060851c3065c4316014a49d34ae1a433b06248200a14a4111e3158600104014533022b8117684460b21ba108374b1cae193c2c9c0e9c0edb9c950fff2743228ec0eaa4e4a1eed0fff2734139a80ec40f770773a12d4146c4e7426f58ee009cf08e0763620706a2f28bbe83140192099feb29a1bf4c51b1bf706dc46dda1a380d2006d106cb866b9c3d41a004f3c2c9c0e9d37a61ffe4e63476783dfc9c943f6a1ffe4e5e43a903c989c941e7a0800890767041393908120877021e03b18814acbd50309066b90d94868e069381a6225643ffc9c9087b203e4a12d8146f31fa1ffe4e3447bd83f5d096c0a37261ca402d7b4a3da403a323a3d56020dc706e70f6651c0e06e6039a8305dd0343ffc9c608ef726670788829aa3ffc9b9c0f7703444e1d8200214d512be47334cd721b291b2e86cd434701a401a4c0698035081a4a22d414d51ffe0a372709214501eb4c464662e837381bf44291264b4e0b6148a37e91bf68dce037401cd6290d1ca080d4c27b51f145d0080304016701221ec10fc051c88ef0535432e23ffc9bc68a3b051f814800a42052203aa03bdc1e4c07b207bba3dec1efe048d048f019980cd24d694593813d876dc399d98c81cda1dac076e03a681da40eec07749b9d051c2122a2a3c0c2c28fe1475a37381d1e2e15065b219690cb8cc4443200399d0cdc8dc703268381c09c0c2eb137f065c66bc216f016f40cdb07d3b36fc99768e5f4398a371c1b9c0dc607338ee0263ec14d5162e0b2702c883b990fb2cc45047d012d8146e4d8d0344135e8987a853566c90e1e989ba4b2f17320f2a80da286d2494e1016d0d1c0d1e029b01b701a8c06e026ce01f7908e2453d120d0cb75f7b8dcc10cc48cfa164221959110c05c0059b0936860b866b91b2e86900350c4a88200a14d59af4051403d631dfd98ba0a8602a28dc0d120c8478046f8209d1b8cb9d946e3827fc0a1865020d18476b51d7065c6680a28fc0a400521029101234123c0666033481ed19ad28b1702c611c183db414d509b00688047d012d8146e4d1b42bc134f4965e4d534593912711db6929c17320aead1b9c06f1070b839ec87a8c0a60a6ab42a46e7037780e120e7726a31351c1db6cc9e07a72145268d4116665c42ef90c58302b43122383917de0bf70375038fc2bb42ef9182e19ae5d4b21b291b2e8dce034701a400de20e17073d81a600d424d2022218dc0d120cc23f02bb3090d1b8c86e946e381ba81c0e073602702a4fa63342c9c1db6b029494e10f51e54d1cd03db41005177c8de7072d01cc408c08461422b04b2d0dca06f8071d8241909048837023885be11ede8b9606e32dfbd8d528dc702d481c61586412da666c146a6234325e14bc146a18ac1005177c8fff02a6015341ecc07c803e521f0936d604b6266c228dc883c8459058f931190a6a868c0805ac0400e8c87c546e3837bc1c74370342ba2305c7b32cb2f05af04a701f1cc5d4423d014503d443b7912dcee6e0cb885bc05bd03b9912dc0b272648333205db514d45cd48c17028d12c9662341b99eed4397d4596ee020a6a84f6029f029bc7bcc4cbe42a31156c8464b9a9182e051a97a7065c42de02dea354c13a909d08986089b4ca746e321b91864e8dc7037282a381cae0e5f039702ee917768ba766528b968c70a452e63ec2ef91b8c86e946e381ba81c740736688b062c028c11191134c0dce06f38385c1cf604f1462baf8a8527ccc6148218e07859391aa51cbe873146e3837381b8d31f63352446f08058ee000a3419ed0cf58ea591b9c0de706fd4b289eec4c398200a2ef90e0a071e039abb9786e701bc41bf40709070bc33e87ff83a980ef20794079d83cf90f4407a52634828de63452cc2288d153c096d311a0bfc17c60ec92cae1b8e06ea06f7c7158230a118132f2b80580e30def437d2371c0dd00dc6073381c1a23ec118508c0cc5004832120981085be21bde86fa46e381ba01b8c0e67071f0ee02038c3ffc96601f52194d30e6163f2dde177cbbb30cb904004204cb4482002102896601e0278e699ae46cbb2d2de54c1005177ccc2b425d025dc0f2c040e259803cbd26f4bce6438222c9c0b22f3b2984e8795162a2305e5b6d2fb897e04c2026112edf03b752cc076f83b7e0a6a8459027b014d50d104bfe44af93004966007d503ad01e001f5c0f67260411ccd335c86ca4366a1a381a4c069803490473224ec2c5c776e8dce25948f899eccc305c88b613820f9c2e091a1807c19a1292cc00faa075a03c003eb81ece4a58460b81848335cc4ad46cba2c5e5a64152496601f0a15ac4beb43d8cbb6a5f4a1dfa5db410050a6a8bbe65db215240a98054d075781f301f3e441e434412ed197b20ede57159329829aa13d8163e095f88b340a5619b2e6b8483a32dd0cb899ae46cb2365d1a3c0690037101a841b7644661d4b237381bf4071607478efdc091484a0024aa14a40a908530053381db10cdcbbfa740905788e152c54460bcb6282ef32ea9178c07a103e601fb858a8cb30060b92d883eac2ef90cb8cb49259a01005177ccb9644b7812e812ee0751077781e58081c0ed765cbaf39926f4859179db4b231e5f0401429aa2ef996e4854902a6015341d5e077e03ca83b7909ec4b88259187c2856b11079163e4b7725be92cbc25383cc2029aa1a2079871726182e19ae46cba1a400d42129c8831472c49d3a1b291b2ecb610d9b2c54460b92db496d28b17895b0400440b12cc096c43cba96c6b4231a48a1f05752c857896b54b555a3b4b5b834701a401a4c0698035081a49ee7cea591b9c0dfa038b039680e630cb20a6ac73d026c12cc01dbe8780027b066b91b2ec4a7434801a8494e41164966c4b4342a481e59a1d52cc03ad41005177ccb3c44bb12cc01e5e8b27221918cb4200a2ef90a98054d25983b9b85df2197117bc0bdf0637018e6225c2b5a59041a897bc08d2606df1341829aa13da117c305dd4b411852eb4893b8f05100b5d4b8e8f829aa13d80b2108be0800853542ef23ffc194c0688030892bbd12de04b8025c81d400ea4077803c903c980f2a0f3a03cf23cfc0f400f4607a381010101c04b6029ab2c001dac84f602c811d96268d2bd095f685ae226822898c65c16340a6ac7652268228980a28337d0f210535429e028dc319ac9758f2305de465ba3ffc95ae8c660633818d00cc00766076781e341e3c07a407bf83e7c0fd40fde07ed212d895b44ac70eed0535427b016423b0c32dd1ffe4ac14617819841d8c0764078b81e841ef607cc03f401fb81fae84b62562aed8d0b5d11fe0a6a8774427b016423a443ffc94b64a5e255da124894b01e260a6a865c47ff92a1d0b780b7a075f81d801e7607c807e7a1fa41fac06650334012d895524a561dcd3b6342d702d7c0b600fc643ef32a20146e41e905dba2a180a8a2c400200ab0191bde86f8437d2371c0dca06e803850399c0e780708073b01c1860563a0658ac0f8a8104e8456811d0b2670070fff252c01fb01fb6076103b103cf81eee07ca252f83b9d76c684b502d702d7c0b600fc747df228dc46e432e72049a37bd0df086f946e381b941b9c0df706ff81c900c5816fd42ca21124117688ae2398a12550a8aad7a94ac14d61ffe07ba252c0f7687ff83c380f10c7a8425b4a55827b4490829aa197194188a3b051f814800a44075403ab03bdc1df4079407b301ef80f804a3d42d7016e416dc415f47b7a1ee509ec059090970535651603dbd0b60415f427b0164084daa6ef4513014500c4a0f4e44d3013c51c2e8dce207b0535651403b6d09ed125673f88b5f03dca2ef9941c8a8e181e9284d1b8c86e44374a371c0dca06ea07038383c1c2c07361817a261c56b413a20802ac064413a1be12186c06e146e421a6017053545df21971927684f4027a813d814de053c24fd927ad17bc0bdf0637018e40ed00f1f906f0bbe432e22f6c0bdc0c36061b830e80eca078c05e7017a80eeac160642da16b8146ec97a08028bbe432e3272d0a9a0a9e03ac83bfc0bd00bd7226523b790b5c05b0051b90579633207c563e011ef893a049d442e2397385dba1740582e888f782f074643a4a371c0dd40def8f83496d24e11270c938849c56292b9fc83a6c997843b499783a8c9978200a1198119c046802068207c0ed4b9c05cfe324e1146e0def437c21be516be05b005930371c0dca0dce03c321e111c6c072903a303a5c0e320e4e074b01c582016499e42a0064d5173e2c168461065c42a42299c0cdc85c414a402aec2d041005177cc98844bb03a980bd205ec1ecca28dc16be05b009bd2b7610f38c7f11e6d040145df311fd10f6043e043f01d39146e08bb4379237991bce8dc70372837380e140e67038401c15956c2a180a8a0d170805a1d191d1c8e8f5ef9340982d71132473f844c403b501d381db40ed7051b816e416dc077143b92e25d88c606d8436ca36d90d1c0d1e034881a981b0e06ca0362835e80b1a040049c5324f092908649056302b69154e08174423485f8200217790bca8aa6063d02b69158e08174268010580b389def90bf05458a450401649b8cc7e48c428de247c100510ec087b021f03a7c0eaa058d2494216b80b720b6e1cfe03aed1d7cc84b0e9d492542d81249075dce7f224a5248881501d3a146e08bb55d70de7832e21bc90de88dc7037401d180e64edfe90864859246f124490efc07b191bb48f6477b03c9c1ef4490642c802c781db487b55cfe216b891bea4be91d00eda64808f6658456a4be0b5c05b905b703db90f7094d10aaf25350144c07a664341b6f829ab23751dde0f162472923a00ed2c74a1ecca28d87130851403bd321a23b14116473f885ae917305901bfd21da5898885ae242e2f8660ef41636052d23550f9a4490076f313290b6007c5451b99fa82c6922d90b5c05b02460307349198422b03f042348200a2ef90c5804ba04bb01e880bd205ec03cca28dc6a488dce601d040145df228dc9170c8b944bb01e88886508ae42e41dc51daf08a273f8488842f9028dc90ec3d9942dc82db891220ed71c0481dc13f348a860805a1754175e0746474723a3d0e928dc70372837380dd40e07038c01c880e0406e6037f102703c34be3b461d826180abc16120a6ac4dc428a1222890e0950d24254878879b3212c3ce428dc90ec487f5ecca3b5d0b720b6e079b321943ce521d87b3285b924383219c0ee29aaf07ab321a23acc14d50eeac4dc428a01eb90a6056ee0a6abd9945b701dc989b8851407aba7e6966f7130e90ca4160665705de4a86859c42aae26ef5643169b827c865892872b86e894287e042d8416085df22f7817be0ece03c703df80b1a484542d7016e416dc40ad43f123f3929a216710aab89bbd2d3696af0c654439204b8eee85df21971162e473d241a22f7817be0c6e031c81e381efc40a82056a16b8146f112e903e481545470402d0bb2074643a4af6651b8e06ea05af816c01bde06fe24122c0403e2d208583cea36c0f392b36479b3da585df22f6c0bdc0f1607bd102a082c085ae02d8108ac3f0520111dec0f2703d8912850b5c05b905b70e7f01edc87b8476d253442abc94d4051306dbc3d341005177cc7ec425d025d81dde05e902f6102a01daeb9fc42d702d7c0b60079c479b228dc1374add84383237380dd00dfa037d236c8200a2ef98f68854c02a682a780efc47b842d7016c082bc87c5605403b79164c0f875beb028dc8f7c47c0029aa11c4120c8def437c21be51b8e06e506e7037dc0e02072903a303938894c05a242d021ea10c7405d4028a019590c8c2d5a0dfc8db20e28c7bc0e2d0e5f4398a371c1b9c0df7037ca36c9eccb13290b720b6e2d5d44a142d7016e416dc0a370fcd23c1d0f0a9de102b002b69154cb2660a6a878003ad01f580f020f2f03e103ebc0f680eb607b3812d88f0c84f623c8014d58f248a26028a11e150f52c7546fe3450842d72e6985470402d1d1e8dce23c4914210b5cf8660a6a8514226187a999bd0edf829aa14508efe1ea6344498dd0d170495832e31d9d0b780b7a075f83c381e740f8f03f401fa88ed80fa74308812d881500ee65cfe216b844ff130e88c88dce0398812d816ec2ede8e7604b68ec505ae1499a16c211449636261d1cfc0caa86d8436d25a490d1c0690021ac1e5a3a4a1da58e94380903c13130d1b9c0dfa038001c58149c474c5e0e054885270efd9642c16ba24cd1cf0fcd41779178c0bc703eab08e10c223c3d42cd016ba114416b88456a4c684521d6a0b5d128688c88dce06fd01c5821180a4e267b46ea1f6f05918e0d3bfb7935164309e10401422b022b8104ec727092b0b1f7bd106ea039b3b80828d4725860bc28f82e40239953dd1c8568548dce06fd42919b528241968548dce06fd11c391b8e0e07071d11c510e6c86ea0374b45c85df2ee000aec857544dfa1561dc0c399c8c82bb80847f408a090547071b88a1eca38343c99b88cdc450cb88494051f81480096c46fd4346028e9474c14d50d1046a7460b828dc6d4a0906424121005177cc23f2320a15d51b8e042c0703826fd09c0860a75590bbe432e23ffc186e0c3a033603368199e07ec425b11ad80eeac6db02c70ded43f8c305c146e46d002bb215d50ab236270200a209d0858444309050e3a438f238f98d828dc706e701ba0150c0dc6037d012096b26241a1b8e06e806e334d8871d21c791c7c8dc706e701ba01cb607311a3c81be882aa2eea146e46ad1bb90dc0d120c96f843792371c1bee99a21b8ca28d02413021048342ed9151e176a8d428a3b03be03c9c0f6204b66a51469a477f83d98883cbbb1454784c9dbee414d58d048a26028a11a49080284120248c47ca348212d9b6b511f10802865c451f814800a420f4e5b52812d86e068906423c0237c73b2209e8cfc8f1e03d203dfe2eac19718c728a3f0290014840a440754077b83be80f280f7b048f019980cd204b6231e119a41db688fa02c70dee83f8cda948c7e8a8e1a15237381bce2b3e4230222388c968dc7070381c381c74073e1c3a82419090496f85ce48e7280dd2b9d9032281ba851ee8a06439b0eab177004f1608028dc6073391905104ebb80071fa10a80dd40e0e137f0dc60733b44e828d0c02d225ed0aa0a6a84f61ca70edb8200a14d58c3684f62316a10480ed4896e11ca2379d1b9c051a5757040145df3187468d6352446e701c140e3c07351a27212e812ec0977076baee91150e26ea12dc0ed76f47040145df318350974097603bc91845151e05460ce9b7dc9a92237380e0a051a1375040162eaa11881e2e081f22eb225b88c08100b8bfb07464747a371c1b9c0e3a039a8ee022f1d17b11cce8734439aa371c0dca0dce03790381c1c740e37088e3173808c28afe028d0a4f9a75c2ef9770045e3471fa1ba81c1c051a149f04b4827042ef90aec857542ac017c50c14051a04dfa1c151b9c0de7088e22bf8230d15283b54d35d735410058b9284100208821ec10fd172a0cb8873107478f7d088e428de23bc1005177c858e22aea15300a9a0a9e02f802f5c096c3cd042bc0f780146e45b30573238e90e3c8dc706e701d182016ef2270f486d143470351c8b42b01015d6a373808e20906437c21b941c9c05a042ea0171083ba8a4e4df907c55bf7b16450d14100b42eb01d191d1c8dc70372837bc0e540741024122d5908f4194a8b04370346f7a1be51b8e0dce06fb81ca40e8c071603988f7f56376980f052b85488473823bc08f407a84261029388aee3dfd424aa37388acca42a120e8535424b011b8091489064296011480df086f9425321b941b9c0b97039601c580e62bf721bee8dfa46e3837380e7c2cc4431d0f5ed19bcd1968aa685918ab534241bf5040145df212d85cd484ba04bb81039e77c12d85cd48a371e7321a281a2ed3fa151e05462232b42a8200a1048104c046604670124009220f1f229b216b8096c0a370240a37bd0df48dc703740399c0e0c3b8084f904b68a3105460846237dd7ba837ea1ffe054903ac03bec1dfc079603d903e3c0f928f9707cf012da2924f865734d14610b5cb9aa759c402e7700445b31cd065c524b44648747a1d211b9c06e8039ac4d3a288225bc0ea2077903cb113707b328b761e5f450e42c740a5a284215241dfc450945bb2e6a9704ac05828d450585bb02db87d341005177cc4e5441301198119c046803bc113700f028b760240a37bd0df08dc7037281ca41cce0e4e02c7113746e600caf432c21e110c8c2339031d016890ab40786544b85f1a26d8f66589a844dc05b704a791f4cb89742c71b2182c83c2a820021779097004b903ca81010101d134216ecf66631ccbb80583b44cf051b98cd829aa28980a2807904c3eb37d9db18edea052ae2a1162e05901ced074d9db1876985df21b980df20705071301cd42576c4b55eefa11e009aa060608e02487c24042ef90dcc0705039a84aed7bbe85f1426a90419d4bbbc8820022018080a043a21d9129c881b44188871053002a42603c092a88ae8941061188ff05d0047b907685dbd08e445bc28ec1efe3c9a1db7078042c8108ac0b603c1e0b2108ae0eaa0764075b21d390b2102a20802865c4233023380f0289064a2ea4a5173dc8def42d802d7c1b8e078443c321d19dbecb9a57c32f6667700f77e096c0401623a221ec10fc04c205270e030c73410056ae8846604678cc684834399d0e6a873646e3837380dd406f206fd01ba4b7ec25b9db243739bee41b99eef41a350d24868e069301b600d9ab0aa0fac85911f6f3d5a177d11cc78ef44550cd70bd3c2398efaa0d948d974366a1a380d200d26034c01a840d2411cc6841258c4387238791b8e06e506e3037dc0df0d17208028def437d2371c0dd00dc60383038f8137ec0922c87422e1f5f442903e8adf8969268dce03652365d1bf40716072f03a3c0d1c0690034c01a861be50cd51b9c0dfa038001c58149c05484533012550898046e7837040145df215300a9a07c803e6c0fb8200a2ef90af043216206a15300a9a0574471fa1ba81c1c4b960802c403443d821f80eca07681bf1237380e120a4e2657065c61e7a16f016f407e907eb0247c0cd03a9646e701bc41c2e0731073d82edd150c19ae43652f2a50d1c069821ea10c9c87ac040145df218b06a46082744d3826fd13ce8e07438221c1918ae8dc7037281ba00bcc0608073381c640df42bac526f0986046fc39d822701161116c8420022134dba19b01001120e8bbe431610cd51b9c0dde0378837e80e120e17038b039681cbc0731073b839ec1d1e435c1a7290e690a8a068a068b8402d179e0bd60312066b90d9a8d2603490d08118ae434461d0812550940048a4443022d9084234db420a011361d050e7c0984275a138e093702702fb5c48342d7a156c100186fa99ae46cba1b350d200d260349029380a9085300533013b8092a89bf424b0381d0e0ca8de46e381ba008840dc6037d0205d6e068906421008ed11e2d0db42e7e8907432e2299c14cc066e566321255171e2b81424b10a100914ab574229433f85df219710c580bcf05eb0331c199c0c570312066b986aac33306cba29980d200495424b28de85df21971186c0c37061d10d108668040144f3213c50a90ab3b4227010a80a52094e0255022d909048bb74220037bd56f8a378217f0a8602a28279909d4844e022008b68483b0ccc116c844e02290279909148a66280335020d3119ff08030540318d090742200221809d4848a42a00128159dd078c120cc28417f3abfe11b8c86e946e381ba81c0e073684f9062c03eb03e9c0f840eb607d78ea591b9c072407478402c0b2aef2268feef2613ae3a9646e7037781bf40709038b03a3c85220fff065301844335c8c1e03ea21b291b2c8d9742dd02dbc0d1c0d1e034803ef91f8e8d2e034c0359c1adc0d9f036881b601b7e06b6037101a841b7642ea04dfa1381527c09a775590e07438221c191b8e06e50374037180e180e1e073f01be808028907429aa32dd0cb884c2052710ad914ae053602a430b050908049621628198919ec0cfb0337218c10cec06750310227590a0a857834790cb7465d031dc5846297e08008907465ba423d590804a40331222d9116ebef7020a84448483a14d514fec29d425001210092a846e21558480865ba18fa142c1005177c84f90261090d50a4c8505427c233780c8a8bf6023c027590894209e0a6a8cb74847a14940cc48c8f03140173067f4325809f00cae431d258c82580259824ad0a3483c6241a08dc04c202702381d0e0c8dc7037401be9371c6701a414a44c84f88e0743832371c0dd00dc6037d23c79f350bbe85df23ffc84d6426c446f03ef96fdea913213681f517700406a46e38381df35416c1e155097824ac3ffc1bee8dfa46e3837381bde37e203ea2f0a90b60424c07df3024c7e3c1005177c8fff2125a23bc08ec0fc75bf783ef908e008276036a1ba51b8e06ea070381cd87cd88b5f78550fff0241237bd1b8e406a205407d4851d0ea6573b410050aec8575420f22958200a38fd6a4686ea041d838382704114a0a3414d5525a06880308a8efa117a1fa88456293183b7056916af415481510c6603f7018460544166884508611814b065c60f3a28ec147e0520029103bdc1e4c0f7b03df03dfc0ccc0611051bc216838b2a4a91b9c0470550d40a8076db057d16be07b960f9215e0580e8dc706e3037681cce2c06437c21be50df486e506e701ba00e100e7606f381c18605618e14200a2ef9603604e842752209d130e08ba023c817c5135ca27a0f6c8b261c6d107ad1b8c8dc7037916e58200ac0f4413c397d602a1cc683ac3da483c9068d7c370a3768470def437d2371c0dd00dc677990b8781a50dfa0398c0988308bd9982e2017504df8854012af0bbe461783c580f400f7a07ef02f380bd40ca683833e2849c2a1b291b2e86cd434701a401a4c0698035081a48218eeefe0a6a86880308905c41f6ebe2819faadf580eea8b5f03f2a18b0146e32e711b91024d1bde86f8437ca1be91b8e06e506e701ba01bee07010394837fc0e320e4e039881c180e720c2e20cea1715db9505e5150c054520ca81181176c84aa0d18849582eb10620080285354270226fd82f60b4660c1a13100a280827426a87ae846f011c0476804955c4189578200a18e80cac84c403230209d08f2042d16b70401441f0abb85dba1740137e8495446f0293c127e89a725a1057805c39059d815040a343baa2a38164c23721bb9409383f2b051516be0a86054710581355e56ee73f81dd673f83b6e0a920eaf03ca83d980f9007cd07c72184416bef6665978120a270a86ca46cba1b350d1c0690069301a600d420692094e0431c116eab4f0228349d832e30294825a8b7a078703ce81e7607ba07c781f200fd007e903f503f581f8c8bb74398a37380e3c412e07d3b02a082183b9a0b22df1e0802c11c443d821fc1d3e075203aa81d600ec80ecf075f304781d6c8aaf02c89148a054104303a75040d14760ef7079301e500f640f6607bd81ef81efe07c003dcb042c0f68c0a8076da2d7ddb1c164417768e5f4398a371c1b9c0e67038f345e8200a2ef981d840f2207d103cd0a98054d1e6807c285df2197118dc063807d7ad1c10b23024679c8b9a6177c865c461b018700fac859170ed0bbe456b103850bdc0c2f078b01e801ef40f9707ef102a2051d037512de079507a3ae69829ab03450a92079603e703e780f8cac54451301a2016beb016164ce0ba81843d9960560523d164c3b4f45dda37381cbe8730437c8371c0dca0df7072338b585df2197118cc0c6f031c81e381efc07ee07e7214d50d100b5f2056a6abc78548f5f4513011c470fe9a5d5de507119cfe0eeea0530b034581640a71e71bc9a85af878585af87b8876301d9978b42ef90cb88bdb061b018700eea8b267189040142260225c2ac2125625182ede177c865c4637018e6046c8dc960350240200ce160727415d9107c1382134e279e146e4073603e02419810816f843792371c1beed1721b8c86e646e3837380de40dfa02302f5e4230c37bd0df28dc706e70379c08c084615ce482538968412095ff41be20802857642baa20e9ba5c10051b8c0df75885040147ff837181bee0e671dc00e8190e0c86e8037d01209120ca3b41bf78b1107df4e1e90b1819ca1ed581b450da48da646d3af7805cc82e73159e8d0dc0d1c0d1e034801a441a5e069c06a381a980d5c0d7b06c381b281b3c0dae036e01b841a6e06b4036001b140d9c06d6037001aa40d70051a029aafda414fe8a461fe882cbc8040401747ff812d4096c04b004b303f3c1dce84955f14037e90fa88dce6fc505ae1f6aae018609619251f140f2957b383c5c0a4d0401429aa2ef9196e865c5fdd22de816f6066807e32ffb44e84066256fc01eb108f404825350a37bd0df0864603280371c0dca0caf432b29d411b8c07290733838780c740a4705aba17c50be4098f063fa14150b6008df1a210fa7829aa1779196e8fff061f814900a4a192543388339c0cac86461350a11e80f58864a02f2a17c87faa0b66456b0f8a07cb804c27c77040042aa82ce97ee22fba08008907429aa1779196eb8795f8701989187e052503388339c0914865642e6819240b4a04a642f2a229c102e855617cb057c8483a32dd1ffe0b2f173503f1d53a629131fc303d690a60047a0241237bd0df28dc706e7037dc0e020711038b015217f1e274203312fe5819fca75045cb812580932049544aba1138115c08b61dcf05de45df219184c9e051242f2a26bd5dd432dd0cb88cba066f019c40cdc8656464f8993c326410010a6a85de465ba3ffc771cbf6d456b0f78416ccbf70461f814940ce20ce7032b219280bca8555059d277c1083411b2196ea742169c866287ff81f517c5005b07ebb05354256029dc25383ed51fad22b5871d485b005af8fd6c7eb82e6a7d073eb97d99143e7c2f0fff1fa9a3f3d1dcc8fa75f2722c9d94ec3ffc5cd40ee743ea2fd2c70f20fc75489bee0865ba3ffc7e1a8b4705af0f9a01f7c8f5a42980fc380cc48cde061f8fca108f008ee160481255207a8471052783738120c870006f7a1be11b8e06e503928399c25a00e4e02cc824fd56f6f78a0cb8848246f7a1be10df28dc70372837380e220725073381d181c9c059903372fc550d040cff15af3ae682ef22ef90a24847104d78adec710417c6191eb2ba196e8fff059783f1d16cc859a1f7b89d080cc4ad3907ad214c008f4048246f7a371c1bee0701039281ca41cb605987ded0c3f7b750907465ba33d819743eec024529d410940064605d305ac8483a1258125c0498024aa22b812ae8b9715092ae89194e055516750fff026c0ee007d720f5a44d3011e8137e8482438321ba037d416b86e6038791c7504a781ffe07d447df216d07e3c3ffc1f9e8ee643d6226987d8685ae05b70e1e47e34fab115ac388045af83f1908f43703437d21ba00e0cf41a0cb88fff1dc7216b87cb83e8945bd83f3d0cd00ee65f5622d7c7d523f1a1f4ebe4e4593b529856b016c00fbcbe9e1f49a1c991c9c8dc70372837180df0b01a0bbc8c4e031409d090bca9951061f817c80aa20bee44bd3e3b8483a32dd7c74048a424c0fa311974b7e2196e86624238ab749f3a22b580b600b5f1f41af86562a43ffc0c580ee747df23f1d65ce23721603237bd0df28dc706e7037dc0e4805942dfb0bbe47ff8f9a016ccb7ef54e98a44c5cd807d45dc00a4f832fa1382192c0b5e16578b1cd7b720c4e02b2827b8573e05094e6a8169058b4381d0e0a870646e3837380dd00dc606fb81cc40df4048244832f91868b8865c47ff816f016f40fcf477323e9d164e2eda15ac05b005af8f9011f8cac060fbd0fff11da03f1d566cbda458a911c0715304004483a2518094404a1058b2b04815ae33f842b10b17d51c08c3e040ba27b9194ef78e177c862c7a633c7357a790c7858b8f8852016858d1ebaac1a82c68b0690b1807d15db40f7e159b41a842538f04e7b4a3da4566d3dfe065bae1e9686e06d14369236995c62068e068f01a400d4c06ca06d701b700d4a06d603548ee6009b489b65ef88f7391974064c58e73b7823d30dfa038b039680e622b80092b065c4ce88e324705c8bba42e31326859319e28200217790c020c0702670775c3afa0adb441b081797a785071e39c2a38201693575757097f17dd19512dd73dd970f53c65196f2e2809c10705039a863997700b8a20e0af7426ccaf6e6151c100b43a323a3d1b8e0dce070381b980e6af5722838eefe08008cb753a1019897b8808174269225f8191c0c7f0cad040042ef232dd08040425021401305162c85f6033e065685bf91c4829aa32dd1ffe2b3d1c3d22d990da28c960347019590db8063c03312296965741a350d24868e069301b440d9af02a151cb5da151c100b43a323a3d0e928dc706e701ba99fe4163877aa141c6ad93d02434302a180a8a0a8e0805a1a281a2e0746474723a3d0e928dc70372837380dd40def07038383c1c74073a070b01ca80dcc0735037f0f5cd162e058e1e9e3d7a9ea18bbe9a7f3d78849b9a289a3f84ed576c638e902c607d182ef232dd7ab68c67031a019800f1a07a407cf819550db48db6434801a440d320da606bd0f5780eecbb631db20fae95f683eb97700e81a7818f562130c098756bf05de465baf52d0c30061903d081f300c5c8da6434801b6853a626b357e105355e9d213d87a783d3d1ea12eb241daed0460bf019161e5e0edf4cd4ad001164cc0ae26f4f4c20802bd36177d040145df2f4b87a64854c02a683b7976c6ee6e69fcd1720c0a315e31ccbb80703b3d2b479381ec5a2e4f2697a2a3d1e1e718f47d26f429d313598d5d50b2207aa5b2187d88797b45c8200a2ef90a98054d02a7017c01f0ebcc7102f07c297e38df5869fc26694200a14d5177c854d054f0eec50bac3d05428a01ea1134c04c213750caf5c3c819198f7410050a6a8bbe5dd60f06478503cdf1734a12e812ee0eef079381e84081c0ed7427b0f38979ca8578051b84de90e0886e5037701c20149c1355022689cf8ce9bbc89e718efb1b6b4ef54863cf1cc6dacbc5577d90401429aa2ef90a98054d03bf01ec40f980ede427b0778477aa3ccf03e12f318798e3e1e0a6a90c71c3e8efd179063bdc572d8256da4ec1645a88c14d5146e3cb6428a2e29830b015d11c7c8e3f437401ba80df40744070702419196c850109c10535434406728195ebb8e1c3c819180f508f8e45270269808f4eefa69b8f0260d9493f1434701140c73cf2790d1c06980368822dd7814845027e3068d03650ef352496f02a79062e641dee810010bbc88b7422801148693a3c86434701b440c629a414627036f90bca8d2617ba01a89e3a410010d1a06a078e90400429aa343c14fc1341546d81b711b7c868e069301a600d4408b74228011487774205e0a6aaf4f1e34229f8268286dc46df21a381a4c069803513420865baefa9253886a043512b2d00d1c0d260368836f8d1ac41e90c3cb18a08008907444301268116cbb670210b4db9e278efcc5cb63c45094e07785e1fc14d514fc1341436e236ed0d1c0690068f81a601aecf0fe0d4086a1434701a401aec0d9777e90ade5e0b056e82ef232dd0c30061903c501dd118be86d146d321b512d16868e034803498086a06a0035e01a683efa2b7a0a6a868836a50b171ddba37380dcc071e039a816381dbc0ed709daa1630689c1dc208dc4116171c0529127f07a407cfae69846f2b57820021171778022de080086990350822dd08a0081755a7bbba877781df96304670c2ef41001120e8535431504378236008a6045b222180884048a5a6da296c108c68ae77aa473219ec0648031433fa824b1e9b85c7014a57c34e32c2ef41a350d24868e0693035d80da206cd50170f2f42c88799865babd3c77be868e034c01b446840863243512b2d0187e47be0d4006dc776d3640253905de57c28bd640adc845c42b0846a434c41a351a3e86924eeba1a380d200d2603689de399e78400873381c19d034371c3934d0ac0e2c0731088e22ee90cb8b42148b5a1a10c44410657de44a71a10414c00a248548489807118483a12290b1c421e6a484d6a196eb420572e9381832081901719c1005177c854c02a682b983e14116476c63ba04797a8e551b9c0705028d137a91ca211241bcc90c3139f040145df2ee650a98054d171584ca43e141469dbe4b2f82ef415d90aeabb92441f017f9a2341005770e04de421688279c3d21630339406d15374a19610d1cead2177cbb8002bb215d509bc8ab7030505f193928bbe85dda2ee90b884c9a32228a4e02610223dc0941b451b4c868e034801b280d524eba46e42c0646f7a371c1bee0701024aa2998115c05d075270b87705d04004417810542be42c9da1641779196e8fff056b0eb2518cc0c67031a018d40ecc0ecf03c683c780f480f7f07cf81fa81fbc0fda44b73b4e85933524829aaec79144c0a7b1d962ecf458a88b6e03f3219550db08db6434701a440d1a06c606bd3aeb8200a15142016ae4442ec81d191d1e874946e3837380dd406f206f781b980dfc311f18ab08279630214d516ee05b903f0a19550a280db647af21a441af43aec03ee22c99d544ebed0d0c0a8e0805a1d191d1e874946e3837380dd4065846f781b980dfc06d846db21a380d22068d0363035e875fc3b031bf0aa74c162e11bc0fcd05d918090e3880fc2baec0fb93aeb03f322db94e9c14d50d100658436c236d90d1c0691034681b181af42e6945b701f9975d6058d23790b1e5f59040042c68158015b49f040b510de706fd01c585b6c849544570299857dc22ee080086d8434701a980d62051a026102938759c100b0c7c214c01ebc93d34284a213826841d191d1e8dc706e70381dc07c3ffc757c8c2f03b203c5c0f420f7b03e601fa00fdc338f1faf0fff1cfe01fb01fb6076203c483cf81eee07ca07e7ba92832501920ca8c100509aa0827446f814090a18120208028bbe426281311a89c665122060bbe4cca226981b9c09bf44dd2376c0e6a12bb42fd011e008ac2ff40be3346e5c118e8f86e701b980e0a0735740d08ef12af051a751f09670258849585df2e9d10a84054404b3812c4092a8df7437e237e95e420dc70372837381c0e0e0f070b01b980e6a34005d0322fbc32ea8c0f03028470109c813c6741684491d2222a180a8a3a6846e32371c0de40e070707813095f4c18b074a608bb566081bc91bcc8de74d08a371c0dca0dce03850399c0e100705039c0e6816800ab5a0617213908e041005115c04560413a261874708dce06fd01c000e1239df424aa275915f608db127f04015d118e898745488ae022b0209d130c3a3846e7037e868449d5e177c86ec038281cd409c089ba48e0027780be291c242fc8383d107e88db22db08bb437a21ba01c5c5cfe0a800a671c08ba0e832e237190dcc8dc706e701bc81c1e071406fd03a3c117688ae024aa14a40a908a6704ef819b9188e13aa09e089c713750de706fd03a3d743418b0146e3a0342ca25ba8392426fd6144138219bc198a740018e14b750de783732513d1b9c09162eb5096e1cf722c5c164c2f1619fa8e7701f0e0fba03cc81ed81f6e07d903ae337a9ced0e7707150388007c383ee80f3207b607db81f640eb8051a73c30530266b39df4527381186f385d69111e11861d3c38801e0d0578738f0bbe46e321b910dd28dc7037281ba81c0e070e038901cd8739405f1426b0c1a84dfce3585df41005085211820802b9bf1ccba1198119c04490950828dc2404100508200411043d810f810fc087f04930249c0eca0768045fa1bc91bcc8dc7037281c281cce0746038403918177c865c5cd1019b9733205f145338135027841718188e2c1a177cb99902f8a135009e084f242a0b2a986230261c274c1005177cb97242a6015380be00f6603e401f340fa005e808b60665108c2932e46e701bc90b8c0b8e05c381c341c3e0e7f06e3837dc0e020746024aab11414cc08ae04aba3298146e08ee0322b5448ba0066e8200a2ef972d084ba04bb01e501e7605e902f60e350cca42ef90cb8b90f1ca8230d8186e061c061d03368179c115f17ffa37380e34046146f321b940e100e460274a2c190b04898605c3855e9ca70e071ca641005729419723352100b72790a3f0290014880cd204490230a1bc91bcc8dc70372837180e14073c038439118cf6866a433288dce037301c140e6a191d5be621bc91bcc8dc70372837dc0e400dff072302bbc0cb884491c8f21718171c2c4503372125514ce08ae0a51214688ddc10050cb8858142ee22c19188e066e42e8812550a52093f420f01679c534c0a56036637a08028bbe432e216f016f405be03f483f58089204614379237991bce86f446e381b941b9c06e806e301c281cce0e46038281cc8160c85dc462302a380be291bb0d08a470109a8082743028139008ac13ca719ae2b60e8c87494941a371c0dd406f2037f382683a321d251b8e06ea0379037bc0dfc311f2507088e0238011852300241a098a18e809c10dce038281ce00c58137a426f21470617414d50d10e24a0adcaf593b9b0e5f43992371c0dd006f4710f0b8705dda397d0e60873246e381b940dd00e46037a01601160c855c02240e20c2304e2c871540a376025040145df215300a9c04490b03058d1c058e240fda41e95bfe465d42704bc59163c3ade089004614379237991b8e06e5039001c641c8c0aef05df22e3808903878265505b971030cb7432c232bd58548c7757c7058d1c071d6282ef22efc0ac2338e0add0bbe4733839b9c3dc16303394dcc208c08461444701120342610060be41796701c3c1e163ccfd6134c0530143f058d0ef0b814860b05f182c62c1082c62bbc82af22fdc5834e164cccc2abc70ce8dc6437321ba51b8e0dce0375038e80e440721039b051f415de66660802862c0413a647508ac06f246f3a371c1b9c070a039e01c7813cc947918af0e4648608bbb832e2e11c3328866e46e7017180dcc191d4379237991b8e06e503900391808920c4729350a670200a2ef933288dce037301cd4104e991d422b0269c0de48de646e381b940e14070804f3a31585756844902f8a2a1c188c098713ad0bbb49172397d0e648dc70374037dc0de804604230a11548f5437380dcc0705039a868d120fa30a2137f0bbe432e231b80c72199446e7014681c3e96320b1a05620add275746e701c140e6ad0467016058d6e612ffb139f058d3643058d5e2d0578058f0bc599fac9da432c438fd0dd4383a0cb885bc05bd03c3c1e7607de451bb29f8200adfc85df41e09163c1e0216ec0a371b81aae4d62b085454751097625310590058f87d187ff8df2116bc079c07c701e181d7c0fc743f283f181f9c07b9025b2e6a851babab85470402d25a884824d0f8746832e237e80e62108c42de02de82ed41779196e86d8436d21a380d2006ca036e036985e7a18c66f70999f0c8ead9bcd0c46c85b98419710b7805be03ef22eed155e0e5f43982371c0dca0e670723051f4ccccd5586c80db3e323a995f4d13919a9bd182ef90cb8b711461b830e81ef40fde1bc5a2898096c0535428a01eb9207a8dce070b814c0a98c14d5177c865c427b0dc450eea8c36061b830e80cd8044904b70acf90de48de646e381b940e1407080275215140a80052908af09e685df219716e228c2f061b030dc0c380c3a033603b1c1e2c07a007cb82f380bd406640667812d80a34053543440dd60194c375d1bb387758200a37bd0df28dc706e7037dc1bce0461423021120111c406e13ae199446e701b980df2191d5af42d7e865ce35e90fcb04591aab0d900253836f26e03374a46e321b991b8e0dce0391066640fc085b11a20847746e6419940eeb0856104f364008ee8dcf40eea991d4ccf81bc91bcc8dc70372837dc0e140e466bb704591b9901f81155e0b8702c0239190dca07301b8f22a185ddc16c46e5a0658463b831e939241b610db4b722434701a4008d40469034681a64283011cc116f06d8491fa1a380d1a4732155e0b8702c021c891c8c8dc703728377c0e14073004f322ed90954acee0cb8b70642de02de86e1234fa45db22a39a94c2a3c0a8c35290bb5352842a30d428846412d8146e120a177c865c5ab9a28dc186c0c37030e030e80cd80bce02f501990199e04824822361985df219716ae68a37061b830e80cd836e146e321b911b8e06e5072f81bc01c2c36424543361c85df219716ae68c36061b8187018740bce02f501990199ed8660f280f3b03d101e940f32b524451b99d385df219716d3c8a3f0290014880f7c07c003db228dc68548dce03848385c6d4a048244832dacd1b8c86e946e381ba81c0e0e3a039b0a4f80be2861558ab36a803dcadab41ede84701a91a2998200aae800c6286250b8336a68200a11e428ec209e1bde86fa46e381ba01b8c0e67071f344e9b4e23f59b1bc1005177c865c5b1ba31b818de0638031c819a81f748a371b2d0d9f809048def437c2371c0dca072907270d1c00fc4b67607e722d690b588ace02e80209d0ab2d9926cd60fce5b3aa1be10dca0e4e1a3801f8916bcaef2080289065b3701f89207036451ebf0b8e177722995a382439071dc100508f208ef0413a15646cc84eda0c7cd5b61bde86f846e381b941bee0720072301255171c089623490dc6437221b991b8e06e506e7037bc0e4c0e5f0389037e8090489065b2122a1868e007e24c8e03d7d6c8a88ef475f0fce45af06c84a6a42ee90950519e0d4086a1435121a380d200d2603688365c1b7c690a177c865c494e0d5dd186c0c37030e030e80cd80bce02f501990199e0fb7451b8d8651b8c86e446e381b941bde06f0070b012096c388a860533146784f325c18129c11626bd086d4469301a686bf08a861b0481209120cb5fa1ac9a1f951b9c2ba0038f08a643f0410051bde86f846e381b940e140e4604f3213c5089c042a045b2209d088005590b0504825acd09069af7237380df2071e161f01209120c87e05acd0ae803f2c1cc468f20bbb43f2a2e1c57401f820c6286325ae6a37bd0df086f946e381b941b9c0df70385039180e6235d505dda2ee9171c049544ab1a338200a2a1813cc84f142150209d0ab208970b0505de465ba1209120cb58b45430d64d1b9c071e073f81d084532064503f02d6680fca865105af01fc946720caf47f3a1b610db28ffe0347034780d540d7b03680138815dc0fdf43f821fd10fea87f647f723fbd0ff087f943fd23fd91fee87fc47fd23fed0ffc0fe645f30337c3104100508f223b44413a37dd0ab208375c6d0dfa070b88ed013cc97060278a2538134c8f166b088dce06fd01cc417768bba45c72c3b86f701c700e3c2c3e03f021005571e062806270209d3f7a847905af07e59ab981f64146e347f58a9065c451b8d4210b780b7a1a948bb69a2db465829aa1a200a2c3567094e34cf835021a850d44868e0348034980d5006d1068f8365c1b7c13410318a18c90bbc940a4a06a3849aa5a30bc0ec80f1703d083dec0f9807e803f703ed90b22d4a20a6a86881a800d410253835315a83b543827c258c8200222980c5408b6420a8d36d108e08461a718276d09c286aa46ab21a380d2006d106cb866b8318c241d116e908a044f81229693a10870cd7125f9a1587319a358d4911b9c071e69a10e8f6a17040145df238e91c7c8e3f46e381ba00dd40dc6073381be81c1c082742412215c4e4a26fe5a76209e25a21ba615cc8e3a438f2371c1b9c07460805b43e86fbad1f06fd4d1ada75450710d24941921c5069848d821a380d9466ba0d42b4e421bd065c43ca03cec0f4a946a0cb885bc05bd03cec0fd20fd603eca2edd0b220e5f4398a371c1b9c0dc60733b4e682b50ae69a3f8d0f958700dce038f344e8350a4740cd7435691ab68d1e069301af81b0c0aee46f510de25390400440ba4f5421d41be9a2e442311bee8dfa46e3837381c7406e6039ab44e820021779695034a6022e222dd6968045202280d274274e34bb4627069050bca940006d32205d0d2006a9251d04004318a775c1b4c8817434801060caa41b711b748dbb4347034780d2006a40354035381a3e0d9709d3b41a834c2b909720422dd120e908a044f8d274274e13b4092fa421c24541001120e8d974366a1a401a4c06a1034901229210e205e690a19ae47ff81e580f6407c947cb83e781f0c8611051b81f050b22347f68ed0fff0cd72d2043e4c633865741845a1342a38201687464747a371c1b9c0e3a68530dfa03988b0e85ddc16445870343e5a35837380e3cd132170e0aaf167f065c468b01a2433741b9924b88dce06fd03a3c588a4472196e86d146d321a380d2006dc036d2b858557851f515ac28d9334c1b450da48da646d3a1a381a3c0690034881a800d6006da035c08e0c32b42ef94e4a040145df215d90aea855802ac8b0fc2f8c15d90aea855a527b0ace104f06a04c97a1a38c93437e80e620e8f171b911c9a12a2c9c5c0eaee6196e86c1436121a381a3c06d106dd342882d9014d5145c0611580b105c46e701c785cd0639a0c62a2900c650b760f8334230f830dce5757061158a90529092b2e0822d704004483a22dd08b884420443141484db210010bbc845c55d30ad185922841805df84c185df21308238004e044dd217c5134c05f859890dc70372837381c0e0e0f039d038580dcc302b0200a2ef962b03280104f0def037f3012867f22e5d663417790ac219f858210907429aa32dd09b03379451d81478147c0755077b01df01e4e07b103dd03de81efc0486065f0ce4109ec33cc461f0154467b490c74db584af0346c10010a6ab382456f229f81aec86bc434701a400d1a0699022e222dd08844e520a6ab3b7421c0257c678c8a7b6703040057aaa35d90d788d7a434701a400d22068d034c834f82346845c423f21108938c1779096c0a3719d52431d0d1a86924347034980da206cd02f2a6dacd8cc14d56728068802ef2ce3815bc856e42a80154833940caf432c218080bca86ca4347034d80d480d5f036a823680980487a4bc00535428a060083d343b6912dccdea0bbc8d76435e235e90d1c0690034881b281b4c0db602f2a4814318c1544923c17795eaa8d764ce386bc962a240f526ae402e146e632e08008907599f21188118c0465074f83bbc1dee077e078703c580f1c080702030121411f40535425b028dc66a484f6029aa177958c085b905b703c1d0f0a855003440c35415b48ac619aa01795447c8ed6187c2908251f053542ef2b1810b720b6e03440c3541e0e878542a802b7915b4843945630349d0d28868e068f01b280d8ac37e5f8e30195850014d56644076a03ba83bb81dcc074e076f03b5c66480688186a8c298096c0a37199509781035414d509e80a6f053b014f04bc0bea20a3804b66161040144b70cc5d08cc08ce0467828dc090086f843728387921ac14d565f4853e09a0abd3c0db88dba46dda47500d1c0d1e0348035d81afe06d103610365c080085de4eba817950ac20c4e056d2317d0aa4057a181ba108572341468177c865c58e621668656c8bde05ef831b818de0638031c833580ed00bcf05eb0329861aa05b965c306f246f3a371c1b9c0df7037cae43996bacb6c65868728437501c412c6418b00b8a05d81963175a99610cb0d0b8a32c842ea0cb3815b48a9f023885a2855f815801f9ca37205ab28a39603418b0209e9a0246e701ce0617411c4d2ec1c991c9c8e4f46e381b941b9c0dc606fb81be00e2a0730072d2ff88200aca9910f6043e045da379d1b9c06f902dcabac9954017c509a804f2430289bf84c38ad68274c197164f685bc05bd83cec0f9007e9652705b905db2397d0e62873246e3837380dd00dc6037c81bd03452241a177c85b90238824191bde86f8437d2371c0dca06e8073381c641c9c070602d02168517f405f148e78abb84d3811585a0e89bf430289e78200a2ef90cb888fa02dc8c96917b605ee061b030dc18742fff46e701b981bdc06f90d1d824190904ac06164c211c00df890540413a1b944dd00456070b1abf98a2211c05ffe917f120d30100200214d50bbc8cb758f6a329842bc8a6f053b014f061aa3226442381584606e8416020a820b8645c3231461f030fc0bca86ca46cba1b310d1c069003488357c0daa06d806dd83578195e86584331231fd0c90196c13ed062e42c302c39750c1b451b4c868e034801b68195e865858cd995182002177915b4855102a90c0dd0842042204230c8550da2868e0365036780bca8c4e15cfae2982ef2c7e463f605e54365236590d98868e068f01a440db006b20361036bc1abc0caf432c2c7f46400062e42bd05898cc8a18a00c784a2e57d0143c5c530c4e1797123382ef236e91b768d1e034801b081b2e05e546270b9190af418ba16ac3e3a08028bbe58e6ac2c10974097604bb817b026f4aff30703a1c1958208dc7037401b451bee06fa03470241909048d8703630237811ce0b2e024aa23bc4e36879c4323015802d44c31562a41005177c88fa18c0a15300a9a054e054f017c00eb207c803e681f400bd00bd703e2a15418dc41a800db806e15fad0400429aa329861aa0ada44238c0dd105c205e429e0c29c635605601f1d05de465ba2db86332056102f2a1b291b2e868e034801b601b760caf432c231dc0cc4933c032407a883450402d0e8c8e8e4747a1d251b8e06e506e701ba80de40def039501d045bb086fe02412269811de0652024aa2d59111e05d608c3040146530c35462ba8410043d810f810fc092703b281da009180ebb445da15400de48de646f3a1bd115b48dc70372837380dd00e6703a301c200e58070503990402c0ac00ebe45b70ae0d0a546462618a311818aa81f880fc0632e130c044613ad04c42059040045df219710aa00ada44238c0dd0828041604170c4fc31968c36061b830e8179c05ea0200abffd1b9c06e60b21add885df2197118de0639189c22db80ac03f3a0ac00fce429aa1779196e856118740b0410a7830a702f2a1b291b2e868e034801b601b760caf432c231dc0cc4864807afa269808f494520802846142302115408520495449b84808200219710b780b7a05bd81f790aa00ada455f8211c606e841604170c379150c310645b7015807e3414d50bbc8cb742b0015841f8cb0e81608214f0614e05e543652365d0d1c0690036c036ec195e86584323031dc16ac8662472b219200dd407ac47138269808f4144a0bbc86d1436921a381a3c0d87036501b14165e128f0bcb30cc05dba397d0e628dc706e701ca40df230d4090530a90a6b0400455f8211c0ac0303747e321050532e2d5a16dc0fc658640bd1d5f1414d50a782f9757c5040145df212e812ec0977079d81e880f4a05e902f60b7611b9c0dfa070b83a3c2016215e57030125514cc08ae09e1068c05bb8a3ad51d02ca0147f0c0217d5cbd1d0a78be5e187cc12a0a6a91d457a7a14f1819c10055c162efa0cb88a3f0290014840a440756077d01e501ecc07be03e0019981db6896e184321a300a380548438a21c591c5c8dc706e701ba01cce07055af7053545df21a2060b28a26029e014505e8e0f4e5834a16e408e2090646f7a1be10df48dc7037281ba00e220e67070f01409140e8bfb160ea137032ea8606143f0f6f42a802b69609a103d46e701c241cee0bbe43160130809d086245815a2fd85ff41c120800af97181a03dbd0aa00ada4423828dc11f43037420a0c12516dc05600f730c3e57770c7a24a1040142b001ee5607a082746e321ba51b8e06ea07038383c0e6c646208ac09a7023c813c10904a28d0e150400421ca4f5440bc28dd818c47515ee4be060b722c08604b05f1426a026fd0c0a13c60c582b5a0c49062c02782279909a8315e08028dc603850aeb10df086e503840c06c104e845632250986022309cf829aabeb50a7c053c60030dc706e703719808c16e5721c1be56034402d58101d1a0e0a0738061709bb832e228fc0a4015220cb885bc05bd03cec0f9007e907eb2cc997cbaf558c6f08bb83848b6d90a52088f09d50dce0e1306e5070f258c8200a1209120ca3a85c690c0e085d065c49bd2b8181c0e870546e3837381bee2dff56db212550d049c6e1bf40716072d039780e622fdc57ef0125514cc6ac2122c052957e3065c566322edd198c0a670c458b968483a32dd0cb88b5745ad21740173e0646024aa19b9092c0cde0245219890c509baa08008535427b0bd3c218e2fbb17a38be4115bc856e42a90109840bc14d514fc1341436e236f90d1c0d26034c035d80d44045c42b722218088443de3bc2bd560aa02b7a1b9c0e5a0398af9582002b1510b720b6e03b8a1dc90aa00ada442382b185e521962429801db1287894d44cb004d0979d05de820c0bee8200abd5856bc048251d42c4297c3a4a710d4086a1434701a401aec06d106cba80b972d88b78226093f820022b790adc8419266905de4346a347d0d24868e0348034980da206d806dd81b34195eaf2e0bcb28db430f1dee82ef232dd177e2f624347035d80da206d8032c231d817cc05f5031722b790c50195223a9068d08ea0bd650d788d7a434801a441b4c0db658b90400456f276fc2b742ddd46ac10010bbc8ade42b7215440aa4bc8e3bdc8c3f065ba347d52129dd7434801898fdac1779196e8d76435e275f50d1c0690036501b701b4c0632461f030fcdb2c35d90d788d7a434701a400d2206ca036e036981b6c0caf579221779196e8bff0647080403174100157d0abe1436c2235c8e34b1702f2c15880ac2419e177c8df746fd2371c1b9c0e07039a841f4346889bf44c3952c82002241d0a6a8fff04078102008120876043b810f010f40489074f01d440ea80eaf075f81d851d8e0ece173fa13d80a7c0a76029e01d3512dc051a17782bba5201699a94593017641d6eaebe45af8a74c3af41d6924942bab46e70379c2eb4a84b08c32ee4459303add5d7c85ae58a919a90cf68ba2c177caebe075ba665108920dce0230a1c140e6a06f246f3268451b8e06e506fb81c801d2e0e4605778bb21188e0c460d11217c509cc4702177c865c4583216090b8c2c4502fc819b90be28a6722ed05de465baba8518b60c3e061f8ba950d1c06d80657abaac0bca8d9646cba34780d2006c206dd8afc82c5432dd0ac20c8e02c4a198923da1b0a0bbc86c10365077342c4c17795d008c4e03140ba395d28868e0365065440bca86584876a490c36cc32dd1afe06d80876819610ce0664624e08af74823195182d7016c01776991142e28eba832e219b9326a852a05330b86824acb89c3174b9445cd485ae173d02dd83ad42b580a340b7712f02101947f0b28051aa99a60d6286b24347034780da20d9606dd1a428805ac54914f05359722028dd62a42ef958a6861502ff0576834c21a690d1c0d26036501b700da8690a187e2c960cc50698434ca1a692702868e0348034980d9406bc036a1e3d8256025b80e9a88b6434c21a690d1c0d26036501b700da8690e189c05610b130a8e4ce72c98120d068e036e1341834c21a650d34868e0348034980d9406a9036a141396228bba86e381c882c142379621417c50c9a19ba0da28da6434701a400d9406a9569d0ede459387c2899e07a8961109bf82ef21b450da4868e068f01b040d9406c002c4a15840bca8c3e21db05300ed90401444789d5d1176898631bd040145df23a190e888dc703740399c0e0c09bf42702269c09a8b07a28161dba31601972344e4b520a6a84f609bd23b5d0a52088f13ad07058316037e81c2e0e7b024aa315c14cc13c6177c8fff16eaa3d980f9007ca43e681f400bd00bd70653017791ffe06481374a19595a0626e653798b295172e2c7a063d82d990bca8ad6165c213285bb08dce07478402d663418b00e0a073826610907429aa2ef90cb8adb116c8a30dc1874066c066d01f955a0606481374a19594dcca6f31652ab2b509f4048a563d029fd092c07e0494e08dc8580c8775437ca37381bf40e17024aa2998115c279a177c865c4637818e019ac0cd707e72b40c0800840142ef219200caca6e653798b295172e2c7a063d81f890bcaa372165c22678580c881746f7a10501b8e08274394811e42d6417790cb8862c169b22a180a8a2d794291019200caca6f316818b29518f605e545ff0b2e109942d0746e70385c1cf64cce3468907d583b053556810b5d569cca74c805c100108028907429aa1779177c865c47ff818b00c9026e9432b29b994de62ca55656a2e5c0914ac7a063d813e8092c0b6642f2a29fd0ac20bfe165c24a70125e049815cf81328102e9cd5020a0162515dc855202be230ec596085bc07732b41d1b9c0709070b81cc41cf60bb6462b8279d1174045604eb2209d130e06e9496885f182ef22ef91ffeb4c20bbc8bbe47ff8b3bc5a062d1b07e783f1d52260648032b29bcc594aac7a063d83ef90bcaa37205ff0b2e1580c85f1426501be90dd00987038309ba8483a17790cb88648032b29b994de62ca545cb8122918f6049602f2a2ff8597084ca0c88a16f0176e912e05df21c140e6a197d1375053548ee8b30014fe8907429aa17790c9026e9432b216c44de6048a4523827b818feac6d4c0a22efc08e813420cb88fff0316028fc0a40052207bba24780f728548432409ba50e2887164717a9b994de60dc706e701ba8172e0dc606ef81c280e7806f90382839981774accc42d901ed1164e293e062bab3b9652ab01858f43dbe176e8e5f54730731963ca2998c9ac1c341c3e04f8140d23cc117705de561301369597668fa09502e9e080084da49472c2b8200228590c08884f08eb06a05646a1a38187c62c64ce66446192e0628520504004483ab1f10a10884e04a38169023ac9bcc080089ee163e21421109c11d61bee8dfa46e3837381c0e0e86039aa8cc957fa3628d1d8237824ac1a6927bc8d26031301b50318c10014708941c0b3904d282ef21a810d42868e034801b441b2e69160c4c1796208a152208008907429aa14e014bc048a443b810f045b414d514b414260c7c195a0cb88dfa039883a3c092a92bf176f06d146d321a380d201951036d0656829aa17790c900a5a0284a1ac50d1c06d1036c018c917cc195a0da4a7510ce925e058a906a6035881340507c1779196e8caf432c22f9832a28cf70c5d05580aed2b5e3223040145df21b980e0a071e039a817c528f28c2702baa2b3c0c140827441f09be9617065c846f011c0092a8476104f2c081b8d0acf104f09064241223795cec12a024ac2ee9171c49e60cb88e67439aa371c1b9c0e5f06fd03a3c22388bba45c701718225612560998205e0bbc8caf432c21924961c100108620436102f0c96195d040145df2135809aa242f0be30bbe4262013155afc163876fc1f0516be1f1a58121256177c8c9e0342a18205adc31380ac22c5a0c648631461fa74287d722d7c3f341f5516be1f921bee8dc706f7abac883a0401820021779196e854a054b01ec01f2c07c1456d275f51aec86bc46bd21a380d200691036e036981b6c621e0cf8198a570215221eb694d40fc904e50a910535427b05a4946d018c6201426ea196e86584657a66cd0c780c8f2483056015b5063e032c21b610db28db64347034780d22068d035701ac41b0e06ca035801b140d2c0d7a04fda13f113deabc115e401f61165e05500b39040049c523258105c081742110211850b41001100c040503af210e49c548ce51a1430fd392417c82f8c2c9c472a92d44e38a37380dcc06f90b7c268700de4948d22db0dce037c811c448342ef90e0a07350c732a4f8cbec10014708941c026613d98318a49013bac2d78b4fc1928133c1812080284700d1d8209d092a842c06fba2b991b8e0b3e332f040145df2209d0858ac320802840c020f051e415cc856a4477811e84768994d28b7066243240656832e22e58c0648ec432e429983560054845dba8e7832e42ef917fc064902f8a19590ab4063a0b450907429aa30fc0c6486d143692369d0d1c0d1e034881a800d8006e0035c012290ce88a7f431d024bc0b448a9f0af928f40be30535448b012580d10acfe177c8bef02fe04e0848321be10df286e506e7037fc0e62180f127f10c726eb040042ef26600287c05e5426d226d9099c65fa0bbca90751c225070099c09b6425f05e58527ab3a82c9046186c726c7c6c7c698c200ca40d51c42ac015992afd959983e990b603eee16be51d65652893a0483237bd0df28dc706e701d180e2cac3a0cb8ab141586815210e2887164717a371c1b9c06ea037a837dc0e140e5b037c839984d66048245dba11f135802e9e0cb887465378a371c0e280e5f47610548558497b182baa2b990bf22afa0cb88def437ca371c1b9c0e5b0398891b48a541f9116bc3efe1e0e8b5e0f0b0401432e23ffc1fae0fda03b081e200f3c0f7603e483f1d16be0b5e03ea23ef911bc090646f7a1be10df28dc70372837381b8c072503a3039381bce071602cc81521558407da42c60ab58104e8ab602d0217248a5414d51ffe2acf427b03b9d08ac088f1177065c5564a14c80cdc85c9064385a187ff83d69192c0a67032e219b919bc9d42155e05c80b41040147ff8a44c53a62a4e423c811e85514054855590aa80104eaa7811b9291c832e2aa9511b60906437ca37380e622aa745c7819b91a0ca9ce176e85aa54e7065c54938a63d0cdc8b8f532f08db0483237bd0df086fa46e381b940dd0074006ff81c180cb88fff0533819b9550a2a6543ea2a7780b60093f42e48fbe838b2a4a91b9c08db037c8906953c2236c120c8def437c2371c0dca070c06ff8387953d4225849fc112850c824fe0cb8a92714cf019b9539ca63e14ce065c43372a63d171e08db0483237bd0df08dc7037281c301bfe04f82ef3065c47ff819b9531e88db048321be10df286fa4372837380dd00dff072703a580e480706152801f51540805b01f7d272345c7936b832e218b009048def437c21be50df48dc70372837380dd0072503948396c0e800dff072703a580e2c07240383038f80a90aa115391aa8605456066e54c7a2e3c11b6093f444b01114544a16560cb88cc6034208f650b5885c50b310401432e219b9531e8b8f046d824fd1074041c150c82d69349e16620ae213820cb88d0605df2a649177c85e653c12745196f0bbe432e23ffc53f607d442d803ef911bc2a054683019b90b92a64e14ce040145df219710cdca98f42e4824fd5290041c251b29e914fc0a49d4c7c197111b629f305ada1a105d342ef90acc05f14533819710cdc8ba602d6216610b92a5220cb88d0603372a73911b629d902cc0a77d0acc05300ca50ba616af0401420e047001374850d0ca50bbe42e48a520156c05f142b3299483a328e4d1b8e047906f784828200a2ef90c5829a90241237bd0df086f9437d2371c0dca0dce0374037181bb4072503948396c1c9c0724071f0209d159c0ba605aba166111bc05c914a4017c50c0c060902ba215d5085c8456055785968200a11e408f4082746e321b911b8e06e5070381d04527c194a0802874a474b2371c0dca0dc6037c105e8200a11e40b54a4060c0c15d2529005f14303018244dfc10050cb8a9220241237bd0df086f9437d2371c0dca0dce0374037180e400729072d81d181bfe0e1e038c839181c9c0e9606f381c900e0c0e3e0413a19b9177c8fff14a30a5940fa885b007df223780b92294802f8a15a0174c2d6e08028bbe431602e3c4e46a956049fa237852348568042b017c5117611ce1495859585df224dc529a291a42b4017c5190c067a42fe050594a40321c168c867a457f8abb88e7019085a342b3852348b5b42e482ef9174ca93c02f8a1350831c15982f8c2ef9239c057442fc02fbcccb42ef90be28abe0613857483cd216c079741f850b603eba1edc85b01ecf07d542d80fbf8310937b8200a1c5120c41c5a52440482437ca37380e2c5ea2080284790413a37191b8e0def2f630fbe42d807d48200a37180e4a07290413a166008f22d6a1cce8735439b2371c1b9c06ea06f7837e80dd28f220e3c15d227d0177a233818ca0800941c040ba25ec4db4a389463417313734209d176e90e51b8d0dc64374a371c0dd40e07074328e3914689068200a209d244211f208028dcf03830209d135c26fe0bbc8bc603eaa5afc3ba41c140e6aa3660a908714438b2371c1b9c0e6751b507365199046e51ad0dda085d0d4f06b31aba8483a1a640d429c2e51b032de0e0a0e8751990d1f4eca9dd78483237bd0df48df646e381ba00dd40e67038301d14177c907d114181969137e86090be3053547ff811b8120c8def437c21be50df48dc70372837380dd00dc603860399c0e8c0dff0384038781cfc0e96038b01cc40e0c0548452b8a2550a7805141453814c07ad49c8d162e0535428a0a27c514085301ebd17ed513b05300f4d0568085d289b42980f4f944b0a2600a60924e4e8264620acc2d6a36de1dea080085de47ff8a221097004b903a801e480f3c8f3f07a301010101c63361ffe285807eb83f681eec07c9142f0a1c10b1807da543d024fd0890058e1dcf0bbe432e217280b90066e4299013e0140e850245fd8645832e2299c0cdc8cde1392248e050c80fff049fa11004f70044c0fb5065c4533814c00cdc84f806770a07829aa3ffc09ec0ee74447813093abc14d54e468b171418a13d84edea77913bd8a0c84ed6093f54252223c76d4223c3a6c24fd176ea3d945cb83378507c0658431d019e9177c89ce0311128d865ba1b610db4868e034801b701b4c0662541a018a0317430f818b69dd620321dba080085de541321528152c0a97075703bec0f600f9603e727ad82ef232dd50188c67031b019800ecc078d065d819610db086d9436d21a381a3c0690034681a800d68069913b5824fd111e278a03bb214993b3ca0293ffc78f431941ef04ed6093f51ecaa01008981ed633940658431d019e9139c14160800890742ef232dd4fc08619030d03b180f14129351ed01b450da887d5434703498472a0591034681a800d82069a03ba23ed90914929c0229022d90b1288b74221275b82ef219714fb08b8f0337233d83f7a8bbf4eb305de449fa2edd47b2844005cb83378325e272445df848e03f7a993f4347035ec0d8227b813e203adc15dc9f060afc067a431d1d118483a1e0847b4048a43e8a8e540ee086280229058a87ff830f80c6486d2468f06c840d8006c8032c215f118f42e1a4f2a0f8653b58241d127ea3d9422003378325e048a53cda30ec0cf4863a0447819610edc929c4f310632457b2490c36941b690d2006994e13059105c701f05127ea3d9456d215f819bc19964ebea18e8e09c10010802a76b049fa11000894088f0413a1dd90840129c040ba1171082c082e2e15065c53bb8776832e21dd114ce088f26a305de465ba1b280db806e1090585e593b5824fd111e044c0ee1065c45c7914a831e031ed392414d50db086da434701a400d400d6f094e0a7f829aa3ffc09ec16fd1dcf0847102f0dce4eaf23621370234286f381c240e2c08bb44e7a277c2a4434783704241d196ea7420318a1b450d1c06a0036e01b840914a6f30cc50631537304958368c6f7065bc10050cb8890646f7a1be10df28dc70372837381b8c0dda072d81d181bfe071603988152114ce09df0277019b9171e246d449fa1128104e8ace023c842e830a927a8e90233a832e237bd0df2908446e3837380d080746315f065c538a09be44e10865946770674d37e415004a3c894e1386237380df20e8711e30906870b84f0824524a7008a422da4e008dce037c81209129e04a802a4252145dbc1c580e62054844ab0bb7832e21c581d1e64c61d0e874546e701ba80e2c0df634650535452f26ea83a329b3c747418c53afa1dd70b45a431c9d1c173867f46a5829ac100510ae11f20c628cfe499f06d186e3037dc2d9c1256177c865c47ff81918146e239d135ba17b8186c0c37061d019b01d8e07ec51dd89b2c48661eba1b8e06e5072f81cb89b4c14184d8a0a4e081ea37380e12631a196e8b7605b7016e40fac87e543f027869191e1e3c43312431c187e1e910eeb25984543015144bb49ac6120ca62d0905065c47ff88eec4d048b7a05bd83afc1e760fcf52a4090cc0f58a69f432483f1908f40482514705ac829aa1779196e85e5519d21b2914f4068e0954a1a600da2103d4319218c51b9c0c3b067b81c240cc48c3f03eca1308164c059104eb23b991f4e84400863845c8200a2ef91ffe267544bb012f01e7c900b4747290cc0dca079143890a1f93160999d201687464747a1d251b8e0dce0375037bc0dcc06fe048325b391d7c1779196e8fff121983d694c9e05e5436521a380da2103d4319218c51b9c0c3b067b81c240cc48c3f03ed2130813ac844c081b11b18200a2ef9196e865c47ff82ff80c920c8e07e3a198908f40cde0241237bd0df08dc70372837180e22072503948399c0e8c0e1e0289217c50cdc868102d622d6d0b30842d0322011c49ae48ed882a41779194c2433130422ffc0c0406490318a75f40da286d246d321a381a3c069006bd81b280d9c06da1307a402d16ec0b6e074723a3d1eae86e506e701c492ef43ffc0ec20fc745b7816d40fa8a5611f7d053542ef232dd0cb88fff02f2a8ce90d948a7a034701a600da206324318a30ec19ee0662466f030fc4bc007da47ad25b9d09840dce06fd038180e120e8f04eb219b908800449022601a041dce8495445b223b8089c255e201696ea1d1f25dc423c12bb828921354bac42ef9196e865c47ff82f7c18dc0639066b03b381fb6a3bb121983d7d4b748b7605b7016e40bb20faf47e727869191e1e6843312431c187e0eee47dd211244b1884614a5c0e1e92da219241f9c847a024124a5c28841779196e85e5436521a380da2103d4319218c51b9c0c3b067b837e80e120662461f83ee90984258c44eb21c391c3c844c06e381b94092a8dc6037c16ce85df219711ffe258745ef833581fb6a58a121983d7d207a8a4e438504c205270a0685bb02ddc47b43ebe1ffe252d52a4095f90ea20f3e45bb02ddc3f343cbe1ffe23bb12ab01d840bbc8fff121983d694abe8bff0301019240c629d7d07e3a1b450da48da645b7816d40d1c0d1e034801f511f7c8d7b036501b380db4056e4f811e0582ef232dd0cb885e5436521a380da20631467ba54c865ba197116ec0b6e05bb88f68486607a947d32323c0cc48cde052709258b73c1779196e8fff075f83cec1f9e8b7605b7016e41f4e8fc643ef2323c0c92066242f2a1b292aae068e077321b440c648c3f03eca5b9d08920b262541065c47ff894850b780b7a079d83f3d176e873146e7090cc207a1eb24a24a51712198791824121be90dd0070626f5066e43a32371ccd044de9206c8a4f26ab0482494b851185df23ffc194c24ac03b088eec48660f5a5277012091bde86f9437d2371c1b9c06e806fb81c441cce0746038b01c1849e0a4f945ff23ef85df29334092a85310288214490a9084fe026b18e387ff8938c3ea43ffc11dc047a07e3a1924207a8dce06fd01c581d1e24cd092b04004200a12091bde86f8437ca371c0dca0dce06e3037dc1cce074606eb81c58495a04955266a8f4c49828817446d95c982ef232dd0cb885e5436521a380da20a4f0318a152119ee0532475304004200a1779177c8fff05ff02ffc0c0423d302f8a75f415b4a3bf040ba2a7c1dce842009680209d098c20fe0a625cfe0bbc8cb75218817950d948d964347034780da20daf0319218c519ee249212198924d196e865c433123378149c103d46e701c581d1e4b1642bc1ea6196e865c5232012091bde86f8437ca371c0dca0dce06fb81c300e220e5b03a303a5c1c3c07160398890cc0c988b4712358198919bc066e523b013e121ac91c80a64049542e8a3ae832e2245848da066e429912bd832e233189ba432dd0cb88662466f030fc0cdca3fa48a524455219832dd0cc48cde061f8913448ac8df746fd2371c1b9c0e07039aa43d8200a914911dc0478476507aa423701644149c148d092b06e646e7037e8485a07aa42370164422fc1256120c8def437d2371c0dd00dc6073381c1808028bbe51f7017c523808c2704dfa215c9b2429380984140a0a6a851446f30bfe0325242e8263082791ed2428832e237e80e2c0e8f11ff066e85df232dd0c920c8e03312337847d8a3f7520f08fd424141005481a241407aba11e011dc0827441d8236c2304639a0802a3b4423c837e9104e8dce041d98e6832e237190dcc8dc706e701c501cbe0dfa0747819b947fc0f5745cf823bc278e2ede11dc0532024aa12702a4414c80a2089fe0a910bbe4483237bd0df48dc703740399c0e0c05f1430a81314270410050cb887a947d3211e809048def46e381c441c6c072903a3019b9173e053205ada1449085a15a615ac857a0cb88716039883a3c0a909137176f040042ef22ffc0c041d7d056d220bc2b741bc934228dc70733907d848328ed02414140032cc1005092a847c446d81bd933d2209e1ffe076103ea2431c2b7417790d249dd7469302ffc9d2c23b91c2c4af03654100508f28e1e470a209e0d082e9e22922ede08dc1256196e865c4312833dc0d0a10e30cc5065c44832120908e008db024aa253c0950054845dba19e45cb417790db88dbb434701a400da20d970b4986318593905c82c916e58200a1d191d1e874946e3837380dd40def037301bf8120c84824413a23bc11b612562838136a120e853542920410118fc0a0e0296013f111ac122a08a016260c948cea08e00ab604c302419107e925d0df10dc643732371c1b9c0def06fd02419090488de047784958200210d40adc8ade45870106422d41001120e8fff04630231c08c80465048783bbc1e1c0788478b01e38100e04060242824384528078045bb01468466e900b43a323a3d1b8e0dce06f7812094682233a519f06c84657c14d50a28103d0ef5064a032481de908f41e16442632de0c920c8f3f7b05de5165018c50da28da6436a21a380d200d26035881b040d8c06c9036501b700dc20695036d01a680bcaa2e9047d08c59164e0769429aa32bd14f40516028a010e80ef4a28f116f0cb7517ba32e846140785429aa6c6914dc0514067f21de9172e4a56080285de465ba16a1169e8abf060382e5c0cfc0bba48420285c0e62890643bd237380e3c1054420f0ae6865ba19890a6a8655463b832bd1e0e8514023881de928ba903d42e2837388b5c1779196e860206470198919bc064907ff81e15173c0b16422708b5d1b9c06f90241211e80c941dea0cb88dfa070301c580e620e8f03372299c173e10ca02a42603c24ac371c733c1779196ea2ac45ff833dc0bca86ca46cba1a380d2006c40368836ec0c648662461d830fc452607824783a1644170e0aaf05dda397d0e608dc7037281c801c8c4862453a063251530177928069d96196f05de465ba337c189c05e5436521a380db0195612be22da0bbc86d1434701b28a01c1005155e04700573210b0413c2b5913f432dd0ce40cdf166f06284021044e4519072946e38def82980269820b48dce070b81c580a908529081b11c885df268d120fa0bfb196d112e176f05de465ba8845447ca27810d19d20829aa28b80a280516028a86c84196ea252466f889540cc486260ebe818c50da286d246d321a381a3c06900353035ec0d8206c90365036780d8a06d6034a831fd0ac2056e4eea810e515dc877a0db8868e03689b1982ef232dd0caa8bff0301032383afa0631456d21b450da4868e068f01b700d7406c50331230fc0ce40b37155d053542ef232dd0bca86ca46cba1a380d200d2e034c01ae41aec06c4036881b601b760631502fa29e8443aa075510f0195519ee0662461f819c8166e04440557022d9161c2b6a443632de196ea21a466f9995865ba195519ee0662461f819c8166e6d8e3f7a8cba426705de431921b450da48da64347034780d2006a606bd81b040d9206ca06cf01b700d8a0695035481af00db405e545ff087dd144c0caf4325195585df287b90a8a100b4747a37380e6a05f14262902c829aa86c5145c0514028b01de943c6a1e4021c81584945411650f14158456d487390aa00aee02b0832dd43aa8c77032a019890c4c060444cfa22982c4c17791ffe06554b5982ffc191c0b9e161f0f0742dc8871d207a853206e701c58b9fc19710b720471081ea8700483437380e2c4cf61b9c0def437c237e80e000716039201cc41d1e0dc70372819b90e4a071907271c9882ef232dd177e19680e90232e819bc19264347034bc0d5806c1036488645187e0cdf0339019610db286da46db234780d200691035d01b141b4c0d7a059b818c5155c060015b505de432e23ffc0c5806324cfb01b491b4c8f07468f01a400d4a06ba034a81af00db40caf432c2180817fe064a0324830180c780ada494521de90f0a8b9e055722d9c0af02167422c811e8207a8dce039203a3c0cdc8b9f02ca9294858b2115142c684c109b30535421ca486432b285382485053542ef2197142028a3f0290014840a44075403ca03d981ef607be03e0015210d100714438aa1c591b8e06e506e701c441cce07080382884c842828bbf42530cb74fdea32e84266a1340ef7018c93b9890c706d3275890d200c7a322f1d120bbd1d180bbd053545df21450420a0f4e42f8a4aed09ac0478143d0bbe465ba2ff80be2a10509098748119741926434701a80421e8c3b061f8337c0f6c865846db213a90d22044906bd03b6d253810c70db51b2a82ef218c933ec0da6434801b68195e860209452431ceb1414d50a280f4e494292bb82002241d0a6a85de5035221dc0878087a03a883abc1d8c0ec7076702018080a0688106b22efc41b606324369236991a3c0690035d01b000d7806da106601779196e9d204657a19610ce00602063b82bdc90ac32dd41ae1d20466f9d1190660535829aa1779418020ca02f2a1b290d1c06d10318a817d0a281b6f1d4f1db809c08491521d80aa602a881d351d748eb7459319fa829aa82ac270206324368a36990d1c0690036081a540db420b0453d028b80a2c08b608730cb74fdea32bd19ee067c0b15053542ef230ec4116a09e02f2a1b290d1c06980368822d90c628a7a40bf05de45f38187817cc0535465ba6c842e680655432c229e80a2808b64e0ba1a610c50067c034701b042c5417790e9aa07545f3830f80c3c0eb745930112408c286f246f32371c0dca0720072305cd015de075e458322e3816dc466a0a6a85de42f2a1b290d1c0d270368818c540be8a2e028b04398200a14d5177c9f9a42a6015380be007cc03e681f400d10817a324c664608008535465ba6c8440708c4e02b0875f43bae063142b722b69218e06d1436927c083eb8882f034703478102e8d7b036081b281b3c06dc036701b80108c1e050577275b00c089d6242bc819890ca8053a0ce9053542ef27ed1400e166b086383b79403606324368a1b491b4c868e068f01a401af606ca036e01b380d781e0502f2a2b693ac48551028a03e1d0f508b2626990535465ba803d0c501fbd428a01ea126988b2607c3a6ae4187e198a3afa06314fae22b690da2857a0347035ec577410010bbc856c02b1015801f1c9fd10ebe8775c0c628817486381b450da48415020b020b81dbc868e068f02db80d400d7b06c381b280db806e106a301b000d8a06c8036702cbc0bca9fdc461f02f981f0e859c08b602c980f8a9102265d05354f0282fb93ac49951432a031d814f40a6e029d071bc67f410010a6a862802c307ef0102e90c7020a83b793f7a851403d42708826988632459301b491f0e8d1e03600af68e649cd3865ba1a351a3e9dee434701a403c3e0dbb0cc51fa7431407eb40bbc928a42b7276e0e12415803b9885354e11279100a28734e080085de4ebe8775c0c628ade42b721b450ac4068e040ba1b280aa817960a6a85de465ba7d65185e0618030c818680f4207ee02f0017840cbc0cbf062fa1a200da286d246d321a381a3c06900346836b80d8006d6035e01b6809f27df23ef210023ed80ade4fbb056e894e05a2d083211720800853542b101580102e8aa7063f819550cb085140c990400486381dd13eb8856c042381580102e87e4420a82db815ec0fb6452701124164c465608008ada44179bda829aa1779196e9dd10344078693cd09f33436e236ed0d1c069006cf81b440daa06d806cb818c53e7a05e54e64a2f9c0c3c0be6028a0195519ee1734382f05de465ba2efc3e64060005ff8195519be0c7f4eea86208f811ef7829aa14543e5c9213218f04004483a14d50bbc8cb7428a87481324c92130eb12649419740cdf0347050f82d000658435001ab80d620631436ca36d90c00060105ff834780d2206a50358035e815b4882f040ba1300084416f34cb4a27bd11ac0a164296048a8211020bc40bc10010ac20c4e0ebe818c515b486d1441781a3837b48d7b218b040042ef232dd3daa1d7d0eeb818c50da286d246d321a381a3c069006c381b280d8a06da02f2a2f9c0c3c0be6056d219890caa88470324077bc102e841602ce01f800fc40f360db78f56865ba18943d029e6f020021779196e85e54365236591b2e86cd4347034780d200d2606bb01b100db006c20350835f80d2410c70f5a215b0108e0817420b06655196e8cdf03390b3b8200232dd15b4882f02a80205d15dc0420021086655120e8cb7466f0337c3c3e86554a6a0191837d4858842e682e5c091484960f4c03b5c1ddc077532230b260f4887a4d26f491032eb512830f481e8d88af911987afa14c0149c67ce0cb8866e4533810053298868546e381d310de406e50230a1b9093dc10010a6a85de4f38017953cdc06ca4b3581a3823a8143e0863835d83ac48ada428a820bcdc2c32dd0c3c66560bbc85e5436521a380daa06d83cb505de4edc079103c781e5802f2a1b290d1c0d76036881b540db0056e4318a76850ac0787e0bbc8cb74f27875f40c62856e4369236990c04760e0bbc8cb7430002ffc0c4c056e4331235e919be069106db0655836e236ed0d1c069006bb01b441b2e1b6e0c6305de465ba78c00adc8d7646bd275f50d1c06910365036d83bf61796080085de4f14215900c001d7d0eeb84e2c56f410010bbc85e5436521b350d1c0d2606bb01a48eecc14d5196e8cba0c9321450e11477b80c6486d14369236990d1c0d1e0348035ec0d9406dc036701af00db41dcc4ef4878140fc007e2079b0632c3b8c1779196e9df7056d21540154e0aa605770179537b4862605ff8198918ee1956080085de42b60211c102e882e0ee6a31e85f741698597c1a351a3e868e034801b44ef24431d086a0d1f4b4581a40280418ca1b7606cd34830d76435e275f50d1c0690036501b701b4c690615bc8aa72669068d4ecd0d1f861f8154015b49c403afb059a0db8075d83b7c77320ac217960800853542ef21a200c64928a4922a1b450d1c068d0365015840bca85542669053542ef232dd3b2606880ed9217790c3c0be705f302b79382675f60bca86ca46cba1a380d200d76036881b540db00dbb02b7218c53b428cba0c93214500ac0708a0a6a8cb743312664519ee0515063f8655834701a400da20dbb3aef0d974348036ecccac1779196e9d85462d0189817fe060002b7235d91af4868e034881b701b6c702a3afa05610add0d1e034801b580db406554cb79bfc86bb21af10d1c0690036e03698268218c63980758a08008c3e02a88317d15b48586042382bd9082a205e08008cb742b082b69105e0817421082118162c867c0c090400429aa1779196e86880e8fa2efc24261d20465d06494324c868e035501ab00d6a06c10364874fd0c000bff0657a1b650db48db6468f01a400d2206ba06d3035e80c648ada461f820bc557410010bbc863146d32369d0d200691035e01b680d700caf430101924180c064a056d220bc102e84210e932241d09c209db052fa129458b4241d0a6a8fff053fa2c59128c2e7a240667de0bbc8cb74e648734d197419220e8a81795332219130d9505de491c0744117cc1b210cb10400465ba18c923f406d14369236991b4e943e0347034780d200691069781a980d5406ac06bd81b040d9406b4036001b200d7806da035c066b415b48caf4423833dc0cf80648040ba1344082a1ce04e71815f015dc058a4cb08241d08a884840a4d090747ff812685c34241d0a6a8fff053fa138421e01cd502c522bb90af88498170d09074251045482ef232dd0cc49926434701b2832a205e5432c2469c83d417790db88dbb434701a400da206d806cb847b0319414d50cb88a7a053d829b80a741be6028a8145039220ed7077701dd40ed885b90238840f5120c8dce06f7a1be11bf40700038b01c900e620e8f06e381b940e4a07190727072600cdc853202a42293c22d6849542e89ab282e2014a0176e945d42a4214c434b21256080085de4e34018c90da286d246d321a381a3c0690035001b280dc20d46036001b200d9c06bc0de921054105e0416041702b690ac205e545f7231d80ca819514e37818a067f4413d22fe120a120e8fff02e701229126c85c142c28af6820021779196e9c53441782f9c37a48d7646bba1af10d1c0d1e034801b280db806ba06d301795155c8631461f9b64865ba70b9187c0c3f0e1d271000c6286d14369236990d1c0d1e034801b700dac06da0331231fc191c19560bbc8cb743000189815b493760cc505de465ba6ae40bca8662436521a380da206d5036c018c518fe702e0bbc9c094d90831380c501c224b9a215800c3c0ada42f2a46a06bb41779196e9c1702f2a36591b2e8d1e0348036bc1b76064c381505de430f02f9824aa1956196e8d7646bd21a380d2206dc06db0198919ee195623aa19560c6286d146d321a380d200d7b036081b280db806bc036d02bb837f62b6a19be31fe0bbc8cb742b0817950c3c0be60331219550cf8058a4227016e437d48b2605c382eed265e11821f74079907db86dbc3d5447510d1a8d1f434921a380d200d260368836ec0d9a690a189c062836e304004318a1b450d1c068d03608205d0842162608008535428a814500a2c1b85434701a341af606c106c381b180d940d9e06d701b70102e8b2e042381084108c0ada4dd4818c50da48d1e035d01b803768855125ef05de465ba1795155c8604432a032380cc48c3f033a215e42c4c16e4189c05de465ba3ffc0bca855105f3817d40c6486d246d3234780d2006c8037001b680caa8cf70331219310ce8906d45bf01709172e049605dba397d0e628dc706e7037dc0e0a049549bd1a3b820021779196e8d27035c81b440daa06d8021ca18c90c628847056d22f9c155c8c3f063f8195519ee0bff0d5c8662822c9b188298196282ef22b79271a15ba0d1014d608008ade4daea106426da1b2a0bca86260cc505de456f215b9155c860008d486b982002177915bc856e4838010640bca845c430001a69249818c6365484350da621a380d40129c36910d7603688649820e067de0bbc8cb7436506ce015bc86bc46bd21a400d220da606db018c5195e8658467b82ffcca8c10010bbc9238020c8179508b88699434d21a401a4c06bc036a015b90c0018c60bbc8cb74b4905a2c0cb086324318a337c17cc66460db086da434701a400d9406dc06d31a42890183138318c14d5177c865c42dc86a2835ce8bdf0637818e40d101af6024aa68ed14cc0dce039886c0017748bb745c386ab911dc08ef0d740f5f82540174009048fce46f7a54341b8e14d40388814407afc10051bee8dfa46e3837381bde06e602412241908e010540413a3d7d08f21aaf1f9d1abb0d7221e88d1ec2ef90cb89ada4533068ed1b9c0e170398845ad35182eea0802865c424aa519c1bee86fc437f2371c0dca06ea06f78397c1c2c074902412241917768bba423801710104e8857021486afc0cdc8a670683970685df21971186e0c3a09e50471355704d0142d05de436e236ed0d1c069003688365c8b8418b0352e2ede0ba264d62a1a53520c58048249b806f98483237bd0df086f946e381b941b9c0df7038501c940e8c0e4e038b01c900e6204954533018b00a909a9545c38595828a0caf85df21971176e85d102e8016640b428cef0337230dc187468ce08028bbe432e218b0122c05c5046f024191bde86f8437ca1be91b8e06e506e701ba01b8c0ddf038501c940e8c0dff038c839380e480731038301ce4176e8bbb4d2e869650bdc0c37061d02f380bd40c2e0d300279909e2842a08b1040142a004d80b2242ef90cb88c6e031c05a1832e218b0349c859945cf8603c0cdc893f42caa2be8190e2d1a08028bbe42d0a168117f40a4f049fa20e815f42aee0bca86260c6313410318a1779196e86282cc104cd0bcb19d322d70837089b0401437301be409048906423b10718d0e8662883e84e0825509e68a3f04828447823780b8a48760cb88cc605c7932c886b24900a0f45be02414253824ac24dccbdc118108c2945e0447901b832e266a4229467ce1b8e06f22df10c3f0c6512d44241212702df0865c437a245590dd00679232d0dc606fb901b8200a2ef90de48de746e3837381b8c0e670382826fd09c0898704c3017c5135c209e0802975a46e701b980e0a09bf42702269cc4a411c40b724b5223521b46332218c60a6a86880b4006328c6e8152127368e2e422b01ba0cbe4397d2086667e0e5c99e8437286e4872da1cb91b8e06e5037901bf0b7ec1005177c862c054301a2820168e8e4cd4a1b9412ec097702f6038581cf44cce0ad42b9e1b9c070526f5074643a4a371c0dd406f2072f81bf8826417790db086da434701a400d940da60319218c5187c500e080085354292018f00cb08cae430903078192c09ef0b79a13f1083413020bbc99ae032c232bd18f6469a3356177a0bbc9946460f018302f2c1d191d1e874946e3837380dd406f2037301bf8b7ec381c9bd4397d0e648dc70374037dc0de85bf6155e0b870b010e5f17770a56328306280cc50de70bad21120230c1779196e9986033121b711b76868e034801b601b2e1693195f05de465ba189819ee05e54cb68caf8a1f012f84db425ec40bc261c2f8c1bd0230424e82dc81186080284e044dfa107080e42ef90c5805f146172399d1b8e39be0a6a8515195f119f0d950907465ba28f84f7c18f04fdc17791a7e91e7469302ffc1b6e32be149c64da09c2646e233e1a9a323a8de648cd21b94171c044830e704004483a2318118e23ee145e1dea0d5226da0a4c29fe26dc198a0bbc8cb7436501b70ca3c43946fbc19710e8c0e97319f144742e8125c88e885e582ef21961195e8c7b064705e585c7867a870389ba865ba1b440db006584657a18e819ee067a461d8c5e826118f8832e21c581d1e18c80a91066e429a0548865ba1a810d44868e069301b440db00dbe08f886318c628cb7865ba33980ce248d6196e8cfa067d832bd234e18c6322c1006134c287e196e86ac036e16ef8c710bbe836d065882302118508ac49ee248018c6134e13c2177c865c45270130831f08a660533814c0092a8df746fd21bf91b8e0dce03750381c0e1c070d039a81d24238004f80337217c5190c281a177c8548493381c510e2c8dc706e701c301cce070504dd2470009c089a602f8a13e00bf0281a0d3022de177c8705039a9289894384e0826114838200a118128bc0456104f0a6604570152129001182196e86a0435121a381a4c06d806df01961195e8c77319d06850cdd0c8f0cc508fa0c60975b8b73a29381b9c40660a5419ba149c04c209d106d1036c018c919be1962122c04960c5721514201687464747a371c1b9c0def03730100508dc04804bea051cc413c1b4431943a3c257e4472080285354c450624c308c048246f7a1be10df28dc70372837381b8c070806f3861c0306684f6076b214a4111e08bb42a42277c08ac09cf44c3082785b703cdd2fe4046e024021be51b9c071602948548847385f50c41c24f82a4418c90cb08caf467b91d58c3922db811fe0f374bf9061f030165f3a0a6a84f6076b214a4111e054849cda1c55175c51421bfe24fe308c186f458b97e6829aa32dd308084f5027b029bc1dac852902a4214c02fe40790479ba283d2f4e86b1435922c98164e068e068f01e611e5c8d270697035d81afe06d1036c036e808720887032c232bd0adc86480331230fc0ce0062e42c30af7838a21c591b8e0dce06e301be4bf0c197108dc0a4f0483237bd0df086f946e381b941b9c0746074b01c58c13c197109048def437c21be51b8e06e506e701d181d2c071605278152130488a6721c7065c42a42295c14ce0530033721e41171e1814434701b440db00632432c230ec0c7419ea196e86b1036e014210c90198a0cb8893e052b04c985dbc14d516dc05d905d703cdd2ff61801428a01e410a605b0e2fe4173a024aa37dd1b8e07142e7f046e0bf685fbc090086f946e701c58149e0548452b814c02d8c1e4211ce17d42fd90a4f2ecb0a4f0bf484dcc2a44295c0a6017390f2117e40baa17dc848b04f3c2fa404014241224192fa808db104f040148b5a37380dcc06f9024122419206e8535423c1745837ca37382238905c2ddd065c4bada24582f6e85ae09e785efd1bde86f946e3837380e8c0716088e2402cbd54100509048906446f0236c0f34882745af17668bcd2402d0e8c8dc706f785ec008dc241a16dc0b7602dc81e691e6e97291e5d093e05c79157853385488200a197116dc14470413a236c120c945d46f7a4211171e0dc705cf935682370293c2eca17780bc5a239c2f2205484b750716852b814c00f2094334507a2db8b9bc19712eb0848046e7037bd0df08700038b03a3c1b8e06e502a421c3014ce05300337213e0171e12cb127f065c4ba3012011bde86f946e3837381cb60746038b01cc40a908a67033722e3c0bb88bbb45b70ba7823c8f37829aa14500f20853002a421c591b9c06f9081ea2dd8b81c5d50ba0c379c1bf44c0a080286e6037c85354413c1005201687464747a1d251b8e0dce0375037bc0dcc06fe024aa5b690b5c5b8a08f25d0a0f208479028a05cf879bc5ba8b9e4299c149c152211ce04782d950dfa024aa2998b61c5351233c283e1e6e86b148cf94d4865ba158015b48d76435e21a380d2006dc06d3019890c5018c6150c05450805a1d191d1c8e8f43a4a371c0dca0dce037501bc81bde0e16037301bf82dfa0ed642c805c502da41256080289160b8185a7c0c6286250a398209d2e0c046e0901065844fd21b651a3c1ac208028857021489e7829aa14500f20846e095da11e02404100508c08461422b022b8966c100508c084614214820dc413c14d50a2a063c029209f78b748662876b22e38163e1e6216fc19d21b9c5b9e0a6a862921af0a4e0261102c82248461837a24a185ddc1209120c847604778209d1e6e847005af079a8805a1d191d1e8dc706e7037bc0dcc16ce45b702dd80b7205d92cbd040142412241908ec40de0f2094d4464b0467828545351192c13c60db104c2052701521225e40b2196e8661076301e2825268fbf46d325a2d0d200435055381af056f417790b388655455311a68b5105de82ef23abc0efc07b103e2a3e392a1a16710aab818c50c64969b46478189823d619561b4c968043480323c97241779196e95570b3c0198918ee107a032aa2ffc2f2c10010db086da46db21a380d2006912a0304004368a36990da8868e0348034980d1a06a0035e01a68a7ec32dd0da28da6434701a400db806da08d28662836e236ed0d1c069006bb0347caa8c109445bc1b451b4c868e034801a340d7855460bbc868d434921a381a4c0d76036881b3415b4863245f385e58331241e8a01c10050cb88686068b82a180a8a0a8e034501754299215500b21059340fac07c207d783cbcab4410050cb8858d0b22a15240f2c0f9707cf15688308963e84dfa269c413c10050a6a865c427b15fc8200a19712c02963644b781e540f400f472ad10400432e257fd100c0807021a858402c5687a407cf83f78ae1c585d0e8c8e8e46e381b941c0e07020b10a1e840f98565a0a6a956e4ac3a145026f4160a4acb211380f5088ee12af0535432e219b9185e07e54ac3a1450addc14d518cc07ee07e72561d0a28568e0a6a956e4ac3a29e80a2808b74acaa1a6522e24e4e080295fc0cb90401432e257e01ddc0ede076b81dd4ab4410050cb885900af821d441d5e0ec7076715688200210050bbc8cb7432e257802bb48c660633818d00f480f9f07ef019550cdc95cf0db10401432e23bbc0efc0f1603c715688200210050cb895c8461781e840f9807ee0949a19b90da28e8f4347037380d1a06e6040ba1080413c14d52adc9587428a0568cae145658337419712b76066e43a32371c1c0e137a2b610bbe432e218b0186e0c3a05e7017a80f5c89a60278a565c38542ef90cb8862c033721d192b2c8dc702f402f5c0f508e0707378269899842ef90cb8862c0637818e4179e0bd607afa23b80a2089a60388a371c9994559c200c19710fc407c503f003cd81eac866e447703a391d1e86e506e701c082abe4aee0802865c4aaf01f880f8a07e0079b03db80cdc950d074723a3d29a80caf4372837381eac8646038101c480dcc08ee02892209d0854255e0802865c47e701f941f1c079c033723a391d1e86e506e701c080dcc0827423b022bc4abc177929a20caf432c2192418f405e5436521b350d1c0d2606bb01a48218e4e4e08028bbe432e21030081c081e020a054c1185e0c37061d03b1c1e2c07a007cb83f780fca87e043eb21dd50c2205900a68853500f5c88ee046f812011bde8dc7038502698278c19712a56861107d794e4826a05f18a948549ca92c19711f3c53920cb88f4729c9040042ef232dd2a1e8c67031a01d980f1a077647d721f990caa8590036c236d90d1c06910346835e8102e90c70563856e832e253e0a7241b610db48db6434701a400d22068d036501b701b4c0d7a086393a2834681a800d320d7a040ba431c2538056e421308b785df2197118de0639076701e380fdc0fce47d7a1f891ddc85900a68853501ebe88ee028821c451b8e0def29ab066e493381d191d1e8dc706e7037bc0e7c070d046f8120111dc04f808042507c503c237c240414d50a280c96195f06d846db21a380d22068d0365035e8218e4e2a0802865c4a55052cd2978066e43a32371c0de40def023021185129c5146177c865c461b030e8a5bc1b946f345179088c0de6486184ea85df252bd17b605ee2947065c433721d191b8e06f226030bbe432e22f7817be0c6e031c85264115c0401423021bc91b8e0dc603808209d08ec255e15de2c1a28bc86f246f32371c0dca0701070f022b812ae88ff140f0edf45af877288b5a37380df2048242540253c17748548473321ba8717c470009c0947a09d10e2e437406f484a7854885df215d928f20bef0be30bbe4573230382bb4514c200c1f4916bc3e9a0e8c874946e381ba81bde0dfe037f01255089408db049fa2ebc483437190dcc8dc706e7037bc1cbe0dfa048324f1c5ddc1118230c241922fe447208028b760483212091774841e023e216a4573420dc1076273e106e1202243424fe1b8c86e646e3837380de40dfa0230a223c24ac19710dcc925c46e702e7c1bf40e8f088e24afc24ac100110de4f5a0a6a8688064b032bd0db0868e035701ac413dc1422080293cf0413a237c2788890646f7a1be11b8e06e506fb81c301c3c0e7e024aa13e0140e85c505c781409099219160d5406ac21890400442f810d040bc4e909d3c1001120e868d035004e0840bc1779274e09b649c0a18c509b485f4030085e582c807c1835021a850d1c069003540365c274e26da189c17961b764d06092c12560bbc868d468fa1a490d1c0690069301aa00da20dbb0366826d9268205e542fa0632820021b290d9a868e069301a600d24045c422108178346a347d0d24868e0348034980da20dbb036684d048b8417790d3093814347030f88dec205d136c841808b90866102f068d43470d2782ef232dd0c6806360a110dc643732371c1b9c0def06fd04471120c893a092b119d0a1105660aeb111c45dda37381cbe873043868371c0dca04f806fb837fc259604954239093f846f890682c68edf835021a850d1c069003540347c09b4840042ef2265c218405e54947081782ef218389aec1b342f2c3498366c2a9c56f41779270a1341056f215b90c648be7270d0548438a238b91b8e06e8096801bd0230c114040bc100115bc856e49c522a9c158e419a17ce06000bcb0aa7102f05de456f215b9154c0ac60bcb05de460f818342f2c227824541a610d34868e069301b700da84d6215de2c1e08028bbe425d025d84dd448106bb4114845bc2e3c9b4c10050e2893680e2b059546e7072488640dbb834701a6022e424fd088a4d82174e2ede1b8e06e506e3037fc9b1c2638413c209d08e4044a127f062c049fa22582cac18402f2c209d099214160b18058e0ee113410c650dce1d1f07460cdd046e048324d4121801be2257e24fe08028bbe425d012f028141005177c8fff02a6015341ecc07ca43e681f400bd00bd726450535465ba3438858c1a38370c14c02a4414c0149c09a6026101521137491030e2d09a609e10562102f0c5709e30e070737830b84dfc4a1837a41185242e1606174e17720984273e0890160620b88ae646e7071e85cf866e84832120908dc4afa0c5812e30980223b8092a8df7437f2371c0dd40e07038a038e81cde0e8603a48402c262012f925a9062c047f82b9825cc930702a4249e10a1c06400cb3065c4294014000cdc864e0cb3049544570460831604bd91b8e0def0703839bc09048b7605bb92e68577058986fb81c040e8c04954805814c4115c065c42302255d0de885d10374019b91c5c05280a910c2e026104e0836d0caf832e211b8149e088f0230a1bc91bcc86f446e381b940dd0074606ff838b820164b0a120c917f20b904c50be306ea0e6d040146e3037dc104e8445092b0401437203878104e841c041b850282a4214c8337431e82f2c1521127e853205c7866e8477049585278548892006328200a2ef90c5806e6037c81c141c3e07380413a131011be04e048e0026e909008c2e4286017e0282419710b780b7a03e401eb1176c85190897103d837ca37381bce118616ec05b90fa50907429aa257812b6122a146e44321bde8dc70e23047a0842048282ef232dd0c30061918bd0c7a0b39097e136d11c00be305c5092b09ee242911730c6504e048e0018542f8c1ba039941354098a26ea080287464747a371c1b9c06f2037301185111c209e184e17c60ba012560cb885310299012550cdc86fe4375074982120817865ba19610db086d94347034780db806e0033a06628387238791b8e06e506fb81d180e2a108c242d04004871081783728dd786e321b991b8e0dce072f83a3c83f44810331432dd0cc4864c46dd234786d7c196117dc86d9468f06ce869306d488e186d487ff81d69164e1d86163c0c3e056f245c831943478360418a84ed4439c33141a38368c1b611b6e868e069301a801a7e11dd11fd05de42fa82f9c0cb091a70c650caf430221b610d1c367a098820fe0802911c46e701b98104e888e0230a1bc90de88dc7037401d180e64446a0dc886e50ded09ff0a2309f618ff0461449fa37990dca37fe0d54138615de1602228c379a20161522155c2b6a141e1932196e868d468fa1a380d2006d80904a36ec8ec41989191c33fa0bbc86d1036c0317917fe32be0d1c1b72196e86d146d321a380d2006dc036d01989191c32be196e868d468fa1a380d2006d1036c036ec18bc8caf467b86628331234986df434786dd4196117cc1796089012560c54058d0c630cb7469da1a791a7e868e0348034980db80da606db91d98483a14d5095c095a09150c5e4657a1961191c0cdf0cc504004219021b840bc31d833141a406cbc13108e042ef917ee47260800885e0433881785fd067a84dd2271827841a380d1a205e18ee19d21a4c1a6a188c04c809d30bbe42702303c4dd41b282f2c15802b742ef9236c05f1426a026184dd42ef9157404c602c122fbc270426984dd41a610d34868e069301b280db806d4219705e5434706ca88b706da832485e5863b865885778581829aa257c08700590116f068e0db106d8434706b1836923478362c1bd122ac86e802e301cc85ddc1005228a8b8e088e22eed1b9c0730439921b980df206e50374037fc0de8093f446d8209d08bc842909050dce06fd049586f3a373837cc19711b8c86e646e3837381cbe0e8f0896911c85df218180c0a1a160adc8da6434806bc82f2a30f831941a406d3441a024ac11247c3c19711bf40716039883a3c2238849545dd225580ba20548433c866e82248fb78230a1bc90de88dc70374037dc0e6444aa229415220cb886f2437a2371c0dd00df703a301cc8092a866e42e88bba86e70de78533866e8342054885dda43a02c0c1b947234197122500bbb45dd21718226c049546fba1bf91b8e06ea038a01d240a9086840cdd065c42e8825580cdc854843a32371c38a4373838b43738398c2ee90b8c05d10cdd049542550bba872fa1cc91ccc8dc7037401ba81bee06f4071781255117e84a90a91073107478402c5ddc2ef90cb88c36061d01eb9134c04c20527014c013ac84f14707a371c38541005177c84ba075301de40f280f3b082e226e91b9c1c160cb885bc05c381d701e0c07b607c3829380984105c46e7102c82002241d0a6a881742452109812b622de0c540562026889da82a88af682002241d10ee043c08b510c11c8d0d9743480dbb86e38e5f83728e4e866f066e82ef232dd0d1a90da215b05de465ba1a812142868e030c01864821414b84ed414d520ee0631485ba14e41b7486de468f01a441ab40d5720d31077217b08ef029a095783480d1f8200210c0837415e85774138481741b943844265826d41b9439841b9470f4371c1b8c209e0bbc8cb7485ba18642160907a0cc5053542ef232dd18be8631430c0343c33141779196e86192121053542ef232dd0d1a8d1f434921a380d200d260368836ec0d9a42560a6a85de465ba1a810d4286a2434701a401a4c06d106cb836f820ee06624687841e80c628c4f0bcb090747ff83dd8245412c8096812560a6a895b022888b7829aa2578088211721bde86f946e3837380e8c073108058bba85df21850184c17c60a6a8d0f030f0632829aa34380c5218c609048906423c811c0413c10d40aa82b7a086a205e08008ac705a7210882b7413844ed4371c6fbc1795102e86cd46930692861389bf86e3837381b8c06f90413a11e424143a3c2016413e080286f9038284151120c883b13750401437301be4104e847809050de706fd01cc408c2846045dd22eed0954049e092b068e1aff0531092b0def46e38dc683688c5f82fd09ba829aa1490144e29fe080286e6037c81209120c8478046f88278703a1c191b8e06e806fb81be8092a88ee09050535427a04ec8200a2ef90dcc070503868387c0e6a09ba42702303c0be285f80282a281911be04f8426a8827824aa1154413c19711bf40700038b03a3c2016054845330299c092a866e4447811b8171e24fe20021972117689de139f0401437301c341c3e0827427c0237c28141a281a2e19ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17530 21625 == pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17530 21625 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 2 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 79, 90, 113, 121, 136, 153, 155, 169, 173, 175, 176, 181, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b39 b45 b56 b60 b68 b76 b77 b84 b86 b87 b88 b90 b96 b103
